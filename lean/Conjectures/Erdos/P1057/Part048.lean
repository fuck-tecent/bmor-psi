import Conjectures.Erdos.P1057.Part047

universe u uA uE uF uG uJ uK uP uX uY v w z

section
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem completion_marked_vertex_sum_eq_average {G : Type*} [Fintype G]
    (P : G → Finset ℕ) {J ell : ℕ} (C : G → Finset (Fin J))
    (q : ℝ) (V : G → ℝ) (n : ℤ)
    (b : GroupMarkedLists P (fun g => ell + (C g).card) → ℂ) :
    (physicalCompletionMass V C ell : ℂ) *
      (∑ L : GroupMarkedLists P (fun g => ell + (C g).card),
        (groupMarkedVertexWeight P q (fun g => ell + (C g).card) n L : ℂ) * b L) =
      (markedDivisorWeight univ P q V (fun g => ell + (C g).card) n : ℂ) *
        groupMarkedAverage P (fun g => ell + (C g).card) n b := by
  have hs : (∑ L : GroupMarkedLists P (fun g => ell + (C g).card),
      (groupMarkedVertexWeight P q (fun g => ell + (C g).card) n L : ℂ) * b L) =
      ((∏ g, q ^ (physicalOmega P g n - (ell + (C g).card)) : ℝ) : ℂ) *
        ∑ L : GroupMarkedLists P (fun g => ell + (C g).card),
          if ∀ g i, ((L g i).val : ℤ) ∣ n then b L else 0 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro L _
    unfold groupMarkedVertexWeight
    split_ifs <;> simp only [Complex.ofReal_zero, zero_mul, mul_zero]
  rw [hs, ← mul_assoc]
  have hm : (physicalCompletionMass V C ell : ℂ) *
      ((∏ g, q ^ (physicalOmega P g n - (ell + (C g).card)) : ℝ) : ℂ) =
      ((∏ g, q ^ (physicalOmega P g n - (ell + (C g).card)) / V g ^ (ell + (C g).card) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    unfold physicalCompletionMass
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro g _
    ring
  rw [hm, weighted_group_marked_indicator_eq_average]
end Bounty
end
section
open Finset Classical
namespace Bounty
section Affected
variable {J K Z : Type*} {N : ℕ} (M : Fin N → ℕ) (B : ℕ)
  (steps : List (Option (J ⊕ K)))
  (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
end Affected
section Stage
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*}
  (n : (g : Fin N) → P g → ℕ) {M : Fin N → ℕ}
  (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*)
  (Δ D : ∀ k c, A k c → Fin N → ℤ) (steps : List (Option (J ⊕ K)))
  (residual : ∀ (tag : Option (J ⊕ K)) s, FullPermutationMixedEvent n S B A Δ D tag s → ℂ)
  (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
  (θ : (Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) ×
    Fin (Fintype.card (FullMixedCommonBirthAddress M B steps))) → ℝ)
  (encode : ((g : Fin N) × P g) → ℤ)
variable [∀ g, Fintype (P g)] [∀ g p, NeZero (n g p)] [∀ k c, Fintype (A k c)]
end Stage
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
  {P : G → Finset ℕ}
  {J ell : ℕ}
  (V : G → ℝ)
  (C : G → Finset (Fin J))
  (q ζ : ℝ)
  (k : ℤ)
  (K : PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P C → ℂ)
  (aux : PhysicalAuxLabels P C)
  (positions : Finset ℤ)
  (f g : ℤ → ℂ)
  (Ψ : ℝ → ℂ)
  (Z : ℝ)
include G sharedInstance1 sharedInstance2 P J ell V C q ζ k K aux positions f g Ψ Z
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_fixed_root_fibers
     :
    physicalFixedRootCorrelation V C q ζ k K aux positions f g Ψ Z =
      (physicalStateMass V J ell : ℂ) *
      ∑ n ∈ positions, ∑ L : PhysicalMarksAt P J ell n,
        if n + k * (physicalD C L.val aux : ℕ) ∈ positions then
          ∑ R : PhysicalMarksAt P J ell (n + k * (physicalD C L.val aux : ℕ)),
            physicalRootPositionTerm V C q ζ k K aux f g Ψ Z L.val R.val n
        else 0 := by
  unfold physicalFixedRootCorrelation
  rw [physical_cutoff_sum]
  congr 1
  apply sum_congr rfl
  intro n _
  apply sum_congr rfl
  intro L _
  rw [← physical_cutoff_sum_at P J ell positions
    (n + k * (physicalD C L.val aux : ℕ))
    (fun R => physicalRootPositionTerm V C q ζ k K aux f g Ψ Z L.val R n)]
  apply sum_congr rfl
  intro y _
  split_ifs with h
  · simp only [physicalRootPositionTerm, h]
  · rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_fixed_root_all_lists
     :
    physicalFixedRootCorrelation V C q ζ k K aux positions f g Ψ Z =
      (physicalStateMass V J ell : ℂ) *
      ∑ L : PhysicalMarkLists P J ell, ∑ R : PhysicalMarkLists P J ell,
        ∑ n ∈ positions, if n + k * (physicalD C L aux : ℕ) ∈ positions then
          physicalRootPositionTerm V C q ζ k K aux f g Ψ Z L R n else 0 := by
  rw [physical_fixed_root_fibers]
  congr 1
  have hf (n : ℤ) :
      (∑ L : PhysicalMarksAt P J ell n,
        if n + k * (physicalD C L.val aux : ℕ) ∈ positions then
          ∑ R : PhysicalMarksAt P J ell (n + k * (physicalD C L.val aux : ℕ)),
            physicalRootPositionTerm V C q ζ k K aux f g Ψ Z L.val R.val n else 0) =
      ∑ L : PhysicalMarkLists P J ell, ∑ R : PhysicalMarkLists P J ell,
        if n + k * (physicalD C L aux : ℕ) ∈ positions then
          physicalRootPositionTerm V C q ζ k K aux f g Ψ Z L R n else 0 := by
    trans ∑ L : PhysicalMarksAt P J ell n, ∑ R : PhysicalMarkLists P J ell,
      if n + k * (physicalD C L.val aux : ℕ) ∈ positions then
        physicalRootPositionTerm V C q ζ k K aux f g Ψ Z L.val R n else 0
    · apply sum_congr rfl
      intro L _
      split_ifs with ht
      · rw [← physical_marks_sum_all P J ell _
          (fun R => physicalRootPositionTerm V C q ζ k K aux f g Ψ Z L.val R n)]
        intro R hR
        simp only [physicalRootPositionTerm, physicalVertexWeight, if_neg hR, mul_zero,
          Complex.ofReal_zero]
      · simp only [sum_const_zero]
    · apply physical_marks_sum_all P J ell n (fun L =>
        ∑ R : PhysicalMarkLists P J ell,
          if n + k * (physicalD C L aux : ℕ) ∈ positions then
            physicalRootPositionTerm V C q ζ k K aux f g Ψ Z L R n else 0)
      intro L hL
      apply sum_eq_zero
      intro R _
      split_ifs
      · simp only [physicalRootPositionTerm, physicalVertexWeight, if_neg hL, zero_mul,
          Complex.ofReal_zero, mul_zero]
      · rfl
  simp only [hf]
  rw [sum_comm]
  apply sum_congr rfl
  intro L _
  rw [sum_comm]
end
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalPhasedPairCoefficient
    {G : Type*} [Fintype G] {P : G → Finset ℕ} {J ell : ℕ}
    (C : G → Finset (Fin J))
    (K : PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P C → ℂ)
    (aux : PhysicalAuxLabels P C) (a b : ℝ) (w z : ℕ)
    (L R : PhysicalMarkLists P J ell) : ℂ :=
  if physicalListAdmissible C aux L R then
    K L R aux * physicalPhase a (physicalSharedFactor C L * w) *
      physicalPhase b (physicalSharedFactor C L * z) *
      physicalPhase (-(a+b)) (physicalD C L aux)
  else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_phased_root_term_scaled
    {G : Type*} [Fintype G] {P : G → Finset ℕ} {J ell : ℕ}
    (hprime : ∀ g p, p ∈ P g → p.Prime)
    (V : G → ℝ) (C : G → Finset (Fin J)) (q a b : ℝ) (k : ℤ)
    (K : PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P C → ℂ)
    (aux : PhysicalAuxLabels P C) (f g : ℤ → ℂ) (Ψ : ℝ → ℂ) (Z : ℝ)
    (L R : PhysicalMarkLists P J ell) (w : ℤ)
    (hf : f ((physicalSharedFactor C L : ℤ) * w) = f w)
    (hg : g ((physicalSharedFactor C L : ℤ) *
      (w + k * (physicalFreeFactor C aux : ℕ))) =
      g (w + k * (physicalFreeFactor C aux : ℕ))) :
    physicalRootPositionTerm V C q (-(a+b)) k K aux
      (fun n => physicalPhase (-a) n.natAbs * f n)
      (fun n => physicalPhase b n.natAbs * g n) Ψ Z L R
      ((physicalSharedFactor C L : ℤ) * w) =
    ((physicalAuxMass V C aux * physicalCompletionMass V C ell /
      (physicalSharedFactor C L : ℝ) : ℝ) : ℂ) *
    (Ψ ((w : ℝ) / (Z * physicalFreeFactor C aux)) * (w : ℂ)⁻¹ *
      (starRingEnd ℂ) (f w) * g (w + k * (physicalFreeFactor C aux : ℕ))) *
    ((physicalVertexWeight L q ((physicalSharedFactor C L : ℤ) * (w.natAbs : ℤ)) *
      physicalVertexWeight R q ((physicalSharedFactor C L : ℤ) *
        ((w + k * (physicalFreeFactor C aux : ℕ)).natAbs : ℤ)) : ℝ) : ℂ) *
    physicalPhasedPairCoefficient C K aux a b w.natAbs
      (w + k * (physicalFreeFactor C aux : ℕ)).natAbs L R := by
  have hs : (physicalSharedFactor C L : ℤ) ≠ 0 := by
    exact_mod_cast (physical_shared_factor_pos C L hprime).ne'
  have he : (physicalSharedFactor C L : ℤ) * w + k * (physicalD C L aux : ℕ) =
      (physicalSharedFactor C L : ℤ) * (w + k * (physicalFreeFactor C aux : ℕ)) := by
    rw [physical_D_shared_free, Nat.cast_mul]
    ring
  have harg := physical_shared_scaled_position C L aux hprime
    ((physicalSharedFactor C L : ℤ) * w) Z (dvd_mul_right _ _)
  rw [Int.mul_ediv_cancel_left w hs] at harg
  unfold physicalRootPositionTerm
  dsimp only
  rw [he, hf, hg, harg]
  rw [physical_vertex_weight_scaled_natAbs, physical_vertex_weight_scaled_natAbs]
  simp only [Int.natAbs_mul, Int.natAbs_natCast, map_mul,
    ← physical_phase_reverse, neg_neg, Int.cast_mul, Int.cast_natCast, mul_inv]
  unfold physicalBarePatternScalar physicalPhasedPairCoefficient
  split_ifs
  · push_cast
    ring
  · simp only [mul_zero, zero_mul]
end Bounty
end
section
open Finset
namespace Bounty
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem invariant_harmonic_supported_error
    (Q T : Finset ℕ) (α β γ α' β' γ' : ℕ → ℂ)
    {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hα : ∀ m, ‖α m‖ ≤ A) (hβ : ∀ p, ‖β p‖ ≤ B) (hγ : ∀ r, ‖γ r‖ ≤ C)
    (hα' : ∀ m, ‖α' m‖ ≤ A) (hβ' : ∀ p, ‖β' p‖ ≤ B) (hγ' : ∀ r, ‖γ' r‖ ≤ C)
    (S : Finset ℤ) (δ : ℤ) (N : ℕ)
    (hT : ∀ d ∈ T, d ∈ Nat.factoredNumbers Q) (hδ : ∀ d ∈ T, (d : ℤ) ∣ δ)
    (hS : ∀ n ∈ S, 0 ≤ n ∧ n ≤ (N : ℤ))
    (hS' : ∀ n ∈ S, 0 ≤ n + δ ∧ n + δ ≤ (N : ℤ))
    {Y K E : ℝ} (hY : 0 < Y) (hK : 0 ≤ K) (hE : 0 ≤ E)
    (hYlow : ∀ n ∈ S, Y ≤ (n : ℝ)) (θ e : ℤ → ℂ)
    (hθ : ∀ n ∈ S, ‖θ n‖ ≤ K) (he : ∀ n ∈ S, ‖e n‖ ≤ E)
    (hsupport : ∀ n ∈ S, (∀ d ∈ T, ¬ (d : ℤ) ∣ n) → e n = 0) :
    ‖∑ n ∈ S, (θ n / (n : ℂ)) *
      star (invariantTripleEndpoint Q α β γ n.natAbs) *
      invariantTripleEndpoint Q α' β' γ' (n+δ).natAbs * e n‖ ≤
      (K * E / Y) * ((A * B * C)^2 * (N : ℝ) * (1+Real.log N)^15) *
        ∑ d ∈ T, 1/(d : ℝ) := by
  have h := invariant_triple_endpoint_exclusion_error Q T α β γ α' β' γ'
    hA hB hC hα hβ hγ hα' hβ' hγ' S δ N hT hδ hS hS'
    hY (mul_nonneg hK hE) hYlow (fun n => θ n * e n)
    (fun n hn => by
      rw [norm_mul]
      exact mul_le_mul (hθ n hn) (he n hn) (norm_nonneg _) hK)
  dsimp only at h
  have hz : (∑ n ∈ S.filter (fun n => ¬ ∃ d ∈ T, (d : ℤ) ∣ n),
      ((θ n * e n) / (n : ℂ)) * star (invariantTripleEndpoint Q α β γ n.natAbs) *
        invariantTripleEndpoint Q α' β' γ' (n+δ).natAbs) = 0 := by
    apply sum_eq_zero
    intro n hn
    have hnS := (mem_filter.mp hn).1
    have hnT := (mem_filter.mp hn).2
    rw [hsupport n hnS (by simpa only [not_exists, not_and] using hnT)]
    simp
  rw [hz, sub_zero] at h
  convert h using 1
  congr 1
  apply sum_congr rfl
  intro n _
  ring
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem selected_four_convolution_error_energy
    {G : Type*} [Fintype G] [dG : DecidableEq G]
    (P : G → Finset ℕ) {q v : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hv : 0 < v)
    (V : G → ℝ) (t : G → ℕ) (T : ℕ)
    (hV : ∀ g, v ≤ V g) (ht : ∀ g, t g ≤ T)
    (hprime : ∀ g, ∀ p ∈ P g, p.Prime)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (g : G) (k : ℕ) (htg : t g = k + 1) (big : Finset G) (hsmall : g ∉ big)
    (b : GroupMarkedLists (fun h : big => P h.val) (fun h : big => t h.val) → ℂ)
    {H : ℝ} (hH : 0 ≤ H) (hb : ∀ L, ‖b L‖ ≤ H)
    (Q : Finset ℕ) (hQ : ∀ g, P g ⊆ Q) (α β γ : ℕ → ℂ)
    (hαfree : ∀ d, ¬ Disjoint d.primeFactors Q → α d = 0)
    (hβfree : ∀ d, ¬ Disjoint d.primeFactors Q → β d = 0)
    {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hα : ∀ m, ‖α m‖ ≤ A) (hβ : ∀ p, ‖β p‖ ≤ B) (hγ : ∀ r, ‖γ r‖ ≤ C)
    (positions : Finset ℕ) (N : ℕ) (hpos : ∀ n ∈ positions, 0 < n ∧ n ≤ N) :
    let c := fun n : ℕ => groupMarkedAverage
      (fun h : big => P h.val) (fun h : big => t h.val) (n : ℤ) b
    (∑ n ∈ positions,
      ‖(markedDivisorWeight univ P q V t (n : ℤ) : ℂ) * c n *
          invariantTripleEndpoint Q α β γ n -
        endpointFourConvolution (fun p => if p ∈ P g then 1 / (V g : ℂ) else 0) α β
          (fun r => selectedMarkedWeight P Q q V (Function.update t g k) t big b (fun _ => 1) r *
            γ (primePoolFreePart Q r)) n‖ ^ 2) ≤
      H ^ 2 * (((markedDivisorBound q v T) ^ Fintype.card G * (1 + 2 * Real.log N / v)) ^ 2 *
        (((A * B * C) ^ 2 * (N : ℝ) * (1 + Real.log N) ^ 15) *
          ∑ p ∈ P g, 1 / (p : ℝ) ^ 2)) := by
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  have he := weighted_small_mark_extraction_error_energy P hq0 hq1 hv V t T hV ht hprime hdis
    g k htg big hsmall b hH hb Q (hQ g) α β γ hA hB hC hα hβ hγ positions N hpos
  dsimp only at he ⊢
  convert he using 1
  apply sum_congr rfl
  intro n hn
  rw [weighted_group_marked_sum_selected_average,
    selected_marked_prime_peel_four_convolution P Q q V t t g k big b α β γ hprime hQ
      hαfree hβfree (ne_of_gt (hpos n hn).1)]
  rfl
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem endpoint_four_bounded_dyadic_transform (S : Finset ℕ) (N : ℕ)
    (hS : ∀ n ∈ S, n ≤ N) (δ α β γ F : ℕ → ℂ) :
    (∑ n ∈ S, endpointFourConvolution δ α β γ n * F n) =
      ∑ i ∈ dyadicNatIndices (Icc 1 N), ∑ j ∈ dyadicNatIndices (Icc 1 N),
      ∑ k ∈ dyadicNatIndices (Icc 1 N), ∑ l ∈ dyadicNatIndices (Icc 1 N),
      ∑ d ∈ dyadicNatBucket (Icc 1 N) i, ∑ a ∈ dyadicNatBucket (Icc 1 N) j,
      ∑ b ∈ dyadicNatBucket (Icc 1 N) k, ∑ c ∈ dyadicNatBucket (Icc 1 N) l,
        if d*a*b*c ∈ S then δ d * α a * β b * γ c * F (d*a*b*c) else 0 := by
  rw [sum_four_dyadicNatBuckets]
  exact endpoint_four_bounded_cutoff_transform S N hS δ α β γ F
end Bounty
end
section
open MeasureTheory Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_local_mellin_geometric_truncation {c : ℝ} (hc : 0 ≤ c) (B D : ℝ) :
    ∃ j : ℕ, 2 ≤ j ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (Y h : ℝ) (S : Finset ℕ) (a : ℕ → ℂ) (N : ℕ),
      0 < Y → 0 < h → h⁻¹ ≤ Y →
      (∀ n ∈ S, 1 ≤ n ∧ n ≤ N) →
      (N:ℝ) ≤ c*Y → Real.log N ≤ c*L →
      (∑ n ∈ S, ‖a n‖^2) ≤ Y*L^B →
      (∫ t : ℝ, (1+|h*t|)^(-(j:ℝ))*‖localMellinPolynomial S a t‖^2) ≤
        (∫ t in {t : ℝ | |t| ≤ L/h}, ‖localMellinPolynomial S a t‖^2)+Y^2*L^(-D) := by
  obtain ⟨j,hj,htrunc⟩ := local_mellin_truncation_power_saving 2 B D
  refine ⟨j,hj,?_⟩
  filter_upwards [eventually_ge_atTop (16:ℝ), eventually_ge_atTop (c*(c+1))] with L hL hcL
  intro Y h S a N hY hh hhi hS hN hlog hE
  apply htrunc L Y h S a N hL hY hh hhi hS _ hE
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 ≤ L := by linarith
  have hlog0 : 0 ≤ Real.log N := Real.log_natCast_nonneg N
  calc
    (N:ℝ)*(1+Real.log N) ≤ (c*Y)*(1+c*L) := by gcongr
    _ ≤ (c*Y)*((c+1)*L) := mul_le_mul_of_nonneg_left (by nlinarith) (mul_nonneg hc hY.le)
    _ = Y*(c*(c+1)*L) := by ring
    _ ≤ Y*(L*L) := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcL hL0) hY.le
    _ = Y*L^2 := by ring
    _ = Y*L^(2:ℝ) := by rw [Real.rpow_two]
end Bounty
end
section
open Finset MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem geometric_local_interval_cover {X : ℝ} (hX : 0 < X) (K : ℕ) {v : ℝ}
    (hv : v ∈ Set.Icc (X/2) (3*X*(2:ℝ)^K)) :
    ∃ i ∈ range (K+1), v ∈ Set.Icc ((X*(2:ℝ)^i)/2) (3*(X*(2:ℝ)^i)) := by
  induction K with
  | zero => exact ⟨0, by simp, by simpa using hv⟩
  | succ K ih =>
    by_cases hprev : v ≤ 3*X*(2:ℝ)^K
    · obtain ⟨i,hi,hvi⟩ := ih ⟨hv.1,hprev⟩
      exact ⟨i, mem_range.mpr (by have := mem_range.mp hi; omega), hvi⟩
    · refine ⟨K+1, by simp, ?_⟩
      have hpos : 0 < X*(2:ℝ)^K := by positivity
      rw [pow_succ] at hv ⊢
      constructor <;> nlinarith [hv.2]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wide_mellin_interval_cover {Y v : ℝ} (hY : 0 < Y)
    (hv : v ∈ Set.Icc (Y/16) (65*Y)) :
    ∃ i ∈ range 9, v ∈ Set.Icc (((Y/8)*(2:ℝ)^i)/2) (3*((Y/8)*(2:ℝ)^i)) := by
  apply geometric_local_interval_cover (by positivity : 0 < Y/8) 8
  constructor <;> norm_num <;> linarith [hv.1,hv.2]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wide_mellin_scale_bounds {Y : ℝ} (hY : 0 < Y) {i : ℕ} (hi : i ∈ range 9) :
    Y/8 ≤ (Y/8)*(2:ℝ)^i ∧ (Y/8)*(2:ℝ)^i ≤ 32*Y := by
  have hlo : 1 ≤ (2:ℝ)^i := one_le_pow₀ (by norm_num)
  have hhi : (2:ℝ)^i ≤ 256 := by
    have h := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (show i ≤ 8 by
      have := mem_range.mp hi; omega)
    norm_num at h
    exact h
  constructor <;> nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_additive_convolution_wide_support (S : Finset ℕ) (a : ℕ → ℂ)
    {Y H v : ℝ} (_hY : 0 < Y) (hH : 0 < H) (hsmall : H ≤ Y/64)
    (hS : ∀ n ∈ S, Y/8 ≤ (n:ℝ) ∧ (n:ℝ) ≤ 64*Y)
    (hv : v ∉ Set.Icc (Y/16) (65*Y)) : localAdditiveConvolution S a H v = 0 := by
  unfold localAdditiveConvolution
  apply sum_eq_zero
  intro n hn
  have hz : localMellinKernelSchwartz (((n:ℝ)-v)/H) = 0 := by
    apply local_mellin_kernel_unit_support
    apply lt_of_not_ge
    intro hb
    rw [abs_div, abs_of_pos hH] at hb
    have ht := abs_le.mp ((div_le_one hH).mp hb)
    apply hv
    constructor <;> linarith [(hS n hn).1, (hS n hn).2, ht.1, ht.2]
  rw [hz, mul_zero]
end Bounty
end
section
open Finset Filter MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_harmonic_four_box_shifted_mean_square {c E : ℝ} (hc : 0 ≤ c) :
    ∀ᶠ L : ℝ in atTop, ∀ Y : ℝ, 1 ≤ Y → Real.log Y ≤ c*L →
      ∀ (D A B C : Finset ℕ) (δ α β γ : ℕ → ℂ) (D₀ A₀ B₀ C₀ : ℝ),
      0 ≤ D₀ → 0 ≤ A₀ → 0 ≤ B₀ → 0 ≤ C₀ → D₀*A₀*B₀*C₀ ≤ L^E →
      (∀ d ∈ D, 0 < d) → (∀ a ∈ A, 0 < a) →
      (∀ b ∈ B, 0 < b) → (∀ z ∈ C, 0 < z) →
      (∀ d ∈ D, ‖δ d‖ ≤ D₀) → (∀ a ∈ A, ‖α a‖ ≤ A₀) →
      (∀ b ∈ B, ‖β b‖ ≤ B₀) → (∀ z ∈ C, ‖γ z‖ ≤ C₀) →
      (∀ d ∈ D, ∀ a ∈ A, ∀ b ∈ B, ∀ z ∈ C,
        Y/128 ≤ ((d*a*b*z : ℕ) : ℝ) ∧
          ((d*a*b*z : ℕ) : ℝ) ≤ 64*Real.exp 2*Y) →
      ∀ T v : ℝ, 0 ≤ T → T ≤ L*Y →
        (∫ t in Set.Icc (-T) T,
          ‖(∑ d ∈ D, δ d * harmonicMellinWeight (t + v) d) *
            (∑ a ∈ A, α a * harmonicMellinWeight (t + v) a) *
            (∑ b ∈ B, β b * harmonicMellinWeight (t + v) b) *
            (∑ z ∈ C, γ z * harmonicMellinWeight (t + v) z)‖ ^ 2) ≤ L^(2*E+17) := by
  filter_upwards [eventually_harmonic_box_mean_square_scalar (E := E) hc] with L hL
  intro Y hY hlogY D A B C δ α β γ D₀ A₀ B₀ C₀
    hD₀ hA₀ hB₀ hC₀ hprod hD hA hB hC hδ hα hβ hγ hgeom T v hT hTY
  let N := ⌈64*Real.exp 2*Y⌉₊
  have hY0 : 0 < Y := zero_lt_one.trans_le hY
  have hb := harmonic_four_box_shifted_mean_square D A B C δ α β γ
    hD₀ hA₀ hB₀ hC₀ (show 0 < Y/128 by positivity) hD hA hB hC
    hδ hα hβ hγ N (by
      intro d hd a ha b hb z hz
      have hp := hgeom d hd a ha b hb z hz
      refine ⟨hp.1, ?_⟩
      exact_mod_cast hp.2.trans (Nat.le_ceil (64*Real.exp 2*Y))) T v hT
  exact hb.trans (hL Y T (D₀*A₀*B₀*C₀) hY hlogY hT hTY (by positivity) hprod)
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_exponential_conductor_range_power_bound
    (hZ : PrimitiveZeroFreeHalfPlane) {c q : ℝ} {r : ℕ}
    (hc : 0 < c) (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcenter : (11/5 : ℝ) * (r : ℝ) * c = 1) (B : ℝ) :
    ∃ J : ℕ, ∀ᶠ L : ℝ in atTop, ∀ jStar : ℕ, J < jStar →
      ∀ N R : ℕ, (N : ℝ) ≤ Real.exp L → (R : ℝ) ≤ Real.exp ((c/512)*L) →
        candidateSmallPrimitiveTypeIMass c L q r jStar N R ≤
          candidateCoefficientWindowMass c L q r jStar * L^(-B) := by
  obtain ⟨J, hnorm⟩ := exists_candidate_character_relative_exponential_bound
    hZ hc hr hq0 hq1 hcenter
  have hdecay := eventually_linear_exponential_profile_le_rpow
    (by positivity : 0 < (3*c)/512) (by positivity : 0 < (3*c)/512)
    0 (4*primeEulerProductUpperConstant) B
  simp only [zero_mul, zero_add] at hdecay
  refine ⟨J, ?_⟩
  filter_upwards [hnorm, hdecay, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (Real.log 2)] with L hnormL hdecayL hL1 hlog2
  intro jStar hj N R hN hR
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  let XA := candidateCoefficientWindowMass c L q r jStar
  have hXA : 0 ≤ XA := by
    apply sum_nonneg
    intro u _
    exact candidate_coefficient_nonneg c L hq0 r jStar u
  have hweight : 0 ≤ XA * Real.exp (-(c/128)*L) := by positivity
  have hD : 1 ≤ Real.exp L := by
    exact (Real.one_le_exp_iff).mpr hL.le
  have hbound := candidate_small_primitive_mass_le c L q r jStar N R
    (fun _ => XA * Real.exp (-(c/128)*L)) (fun _ _ => hweight) hD hN (by
      intro d hd f hf ψ _ hψ
      have hdpos : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
      have hdN : d ≤ N := (mem_Icc.mp (mem_filter.mp hd).1).2
      have hffilt := mem_filter.mp hf
      have hfpos : 0 < f := lt_trans Nat.zero_lt_one hffilt.2.1
      have hfdvd : f ∣ d := Nat.dvd_of_mem_divisors hffilt.1
      have hfle : f ≤ d := Nat.le_of_dvd hdpos hfdvd
      have hfL : (f : ℝ) ≤ Real.exp L :=
        (Nat.cast_le.mpr (hfle.trans hdN)).trans hN
      have hdf : d/f ≠ 0 := (Nat.div_pos hfle hfpos).ne'
      have hdfL : ((d/f : ℕ) : ℝ) ≤ Real.exp L :=
        (Nat.cast_le.mpr ((Nat.div_le_self d f).trans hdN)).trans hN
      exact hnormL jStar hj f hfpos hfL ψ hψ (d/f) hdf hdfL)
  have hlog : Real.log (2*Real.exp L) ≤ 2*L := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.exp_ne_zero L), Real.log_exp]
    linarith
  have hlog0 : 0 ≤ Real.log (2*Real.exp L) := by
    rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (Real.exp_ne_zero L), Real.log_exp]
    positivity
  have hcardN : (Icc 2 R).card ≤ R := by rw [Nat.card_Icc]; omega
  have hcard : ((Icc 2 R).card : ℝ) ≤ Real.exp ((c/512)*L) := (Nat.cast_le.mpr hcardN).trans hR
  have hsum : (∑ _f ∈ Icc 2 R, XA * Real.exp (-(c/128)*L)) ≤
      Real.exp ((c/512)*L) * (XA * Real.exp (-(c/128)*L)) := by
    simp only [sum_const, nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right hcard hweight
  calc
    _ ≤ ((2*primeEulerProductUpperConstant) * Real.log (2*Real.exp L)) *
        ∑ _f ∈ Icc 2 R, XA * Real.exp (-(c/128)*L) := hbound
    _ ≤ ((2*primeEulerProductUpperConstant) * (2*L)) *
        (Real.exp ((c/512)*L) * (XA * Real.exp (-(c/128)*L))) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_left hlog (by positivity [primeEulerProductUpperConstant_pos])
      · exact hsum
      · exact sum_nonneg (fun _ _ => hweight)
      · positivity [primeEulerProductUpperConstant_pos]
    _ = XA * ((4*primeEulerProductUpperConstant) * L * Real.exp (-((3*c)/512)*L)) := by
      have hexp : Real.exp ((c/512)*L) * Real.exp (-(c/128)*L) =
          Real.exp (-((3*c)/512)*L) := by rw [← Real.exp_add]; congr 1; ring
      calc
        _ = XA * ((4*primeEulerProductUpperConstant) * L *
            (Real.exp ((c/512)*L) * Real.exp (-(c/128)*L))) := by ring
        _ = _ := by rw [hexp]
    _ ≤ XA * L^(-B) := mul_le_mul_of_nonneg_left hdecayL hXA
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Physical
variable {I K : Type*} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g, ∀ p : ↥(P g), NeZero p.val]
  (C : K → Fin N → Finset (Fin J)) (k : K → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (retention : I → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PhysicalFullLedgerEvent (tag : Option (I ⊕ K))
    (s : FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B) :=
  FullPermutationMixedEvent (fun g (p : ↥(P g)) => p.val)
    (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
    (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)) tag s.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable abbrev physicalFullLedgerEventFintype (tag : Option (I ⊕ K))
    (s : FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B) :
    Fintype (PhysicalFullLedgerEvent C k tag s) :=
  fullPermutationMixedEventFintype (fun g (p : ↥(P g)) => p.val)
    (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
    (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)) tag s.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalFullLedgerEventTarget (tag : Option (I ⊕ K))
    (s : FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B)
    (e : PhysicalFullLedgerEvent C k tag s) :=
  fullMixedLedgerTarget (fun g (p : ↥(P g)) => p.val)
    (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
    (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)) tag s e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalFullLedgerEventPhase (tag : Option (I ⊕ K))
    (s : FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B)
    (e : PhysicalFullLedgerEvent C k tag s) : ℂ :=
  fullMixedLedgerPhase (fun g (p : ↥(P g)) => p.val)
    (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
    (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j))
    (fun j H x e => physicalFullGlobalEdgePhase (C j) (k j) H (ω j)
      (fun g p => β g p / V g) ρ V x e) tag s e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalFullLedgerEventWeight (tag : Option (I ⊕ K))
    (s : FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B)
    (e : PhysicalFullLedgerEvent C k tag s) : ℝ :=
  fullPermutationMixedEventWeight (fun g (p : ↥(P g)) => p.val)
    (fun j g => physicalFullSharedIndices (C j g)) B (fun j _ => PhysicalAuxLabels P (C j))
    (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j))
    ω (fun g p => β g p / V g) retention ρ V tag s.2 e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PhysicalFullTraceEntry :=
  FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B ×
  PhysicalMarkObservation P ell C ×
  FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalFullTraceObservation (tags : ℕ → Option (I ⊕ K))
    (cut : ℕ → Fin N → Finset (Fin J)) (i : ℕ)
    (s : FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B)
    (e : PhysicalFullLedgerEvent C k (tags i) s) : PhysicalFullTraceEntry (P := P) (ell := ell) (B := B) C :=
  (s, physicalFullEventObservation C k (cut i) (cut (i + 1)) (tags i) s e,
    physicalFullLedgerEventTarget C k (tags i) s e)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [∀ g, ∀ p : ↥(P g), NeZero p.val] in
theorem physical_full_ledger_event_phase_norm_le (tag : Option (I ⊕ K))
    (s : FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B)
    (e : PhysicalFullLedgerEvent C k tag s) :
    ‖physicalFullLedgerEventPhase C k ω β ρ V tag s e‖ ≤ 1 :=
  full_mixed_ledger_phase_norm_le _ _ _ _ _ _ _
    (fun j H x e => physical_full_global_edge_phase_norm_le (C j) (k j) H (ω j)
      (fun g p => β g p / V g) ρ V x e) tag s e
end Physical
end Bounty
end
section
open Finset Classical
namespace Bounty
section
variable {J K G : Type*} [Fintype G] [DecidableEq G]
  {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
  {M : G → ℕ} (S : K → ∀ g, Finset (Fin (M g)))
  (A : ∀ k, SharedActiveLabels P (S k) → Type*) [∀ k c, Fintype (A k c)]
  (Δ D : ∀ k c, A k c → G → ℤ)
  {b B : ℕ} (h : b ≤ B)
  (ω : ∀ k c, A k c → ℝ) (μ : ∀ g, P g → ℝ) (q : J → ℝ) (ρ : ℝ) (V : G → ℝ)
end
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_dyadic_block_decay {c q theta : ℝ} {r : ℕ}
    (hc : 0 < c) (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcenter : (11/5 : ℝ)*(r : ℝ)*c = 1) (htheta : theta < 1/2) (B : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ jStar : ℕ, 0 < jStar → ∀ (h : ℕ) (R : ℝ),
      Real.exp ((c/512)*L) ≤ R → R ≤ Real.exp (theta*L) →
      ∀ Q : Finset ℕ,
        (∀ d ∈ Q, R/2 ≤ (d : ℝ)) → (∀ d ∈ Q, (d : ℝ) ≤ R) →
        ∀ i j : ℕ,
          primitiveCharacterBlockNorm Q
            (∑ p ∈ dyadicNatBucket (candidateQBand (c*L) 0) i,
              ∑ n ∈ dyadicNatBucket (Icc 1 ⌊16*Real.exp L⌋₊) j, fun f χ =>
                if Real.exp L < ((p*n : ℕ) : ℝ) ∧ ((p*n : ℕ) : ℝ) ≤ 16*Real.exp L then
                  (if p.Coprime h then (1 : ℂ) else 0) *
                  (if n.Coprime h then (candidateRemainderCoefficient c L q r jStar hr n : ℂ) else 0) *
                    χ ((p*n : ℕ) : ZMod f)
                else 0) ≤ Real.exp L * L^(-B) := by
  filter_upwards [eventually_candidate_factor_two_block_decay hc hr hq0 hq1 hcenter htheta B]
    with L hblockL
  intro jStar hj h R hRLo hRHi Q hQD hQR i j
  have hSpos : ∀ p ∈ candidateQBand (c*L) 0, 0 < p := by
    intro p hp
    exact ((mem_dyadicPrimeBand_iff (c*L) 1 (6/5) 0 p).mp hp).1.pos
  have hTpos : ∀ n ∈ Icc 1 ⌊16*Real.exp L⌋₊, 0 < n :=
    fun n hn => (mem_Icc.mp hn).1
  exact hblockL jStar hj h R ((2 : ℝ)^(i+1)) ((2 : ℝ)^(j+1)) hRLo hRHi Q
    (dyadicNatBucket (candidateQBand (c*L) 0) i)
    (dyadicNatBucket (Icc 1 ⌊16*Real.exp L⌋₊) j) hQD hQR
    (dyadicNatBucket_subset _ _) (dyadicNatBucket_subset _ _)
    (fun p hp => dyadicNatBucket_upper_scale_real _ hSpos hp)
    (fun n hn => dyadicNatBucket_upper_scale_real _ hTpos hn)
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Physical
variable {I K : Type*} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  (C : K → Fin N → Finset (Fin J)) (k : K → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (retention : I → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (hV : ∀ g, V g ≠ 0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSelectedEdgeBlock (j : K) (aux : PhysicalAuxLabels P (C j))
    (σ τ : PhysicalPermutations (Fin N) J ell) (R : PhysicalMarkLists P J ell)
    (F : GlobalBirthJointState (fun g (p : ↥(P g)) => ZMod p.val) → ℂ)
    (s : PhysicalBoundedMarkState P J ell B) : ℂ :=
  physicalObservedMarkRow C k ω β retention ρ V hV none
    (fun o t => if o = .inl σ then
      physicalObservedMarkRow C k ω β retention ρ V hV (some (.inr j))
        (fun o u => if o = .inr (some ⟨j, aux⟩) ∧ u.1 = physicalPermuteLabels τ R then
          physicalObservedMarkRow C k ω β retention ρ V hV none
            (fun o v => if o = .inl (physicalInversePermutations τ) then F (physicalMarkRawReadout v) else 0) u
          else 0) t
      else 0) s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_edge_block_eq (j : K) (aux : PhysicalAuxLabels P (C j))
    (σ τ : PhysicalPermutations (Fin N) J ell) (R : PhysicalMarkLists P J ell)
    (F : GlobalBirthJointState (fun g (p : ↥(P g)) => ZMod p.val) → ℂ)
    (s : PhysicalBoundedMarkState P J ell B) :
    physicalSelectedEdgeBlock C k ω β retention ρ V hV j aux σ τ R F s =
      (((Fintype.card (PhysicalPermutations (Fin N) J ell) : ℝ)⁻¹ : ℂ) ^ 2) *
        (ω j (productActiveMemorySplit (fun g => physicalFullSharedIndices (C j g)) B
          (physicalFullMemoryState (C j) (physicalPermuteLabels σ s.1) s.2.2)).1 aux : ℂ) *
        if physicalListAdmissible (C j) aux (physicalPermuteLabels σ s.1) (physicalPermuteLabels τ R) then
          jointRawTensorCutoff B
            (physicalFullEdgeRawRow (B := B) (C j) (k j) (physicalPermuteLabels σ s.1)
              (physicalPermuteLabels τ R) β ρ V aux) F (physicalMarkRawReadout s)
        else 0 := by
  unfold physicalSelectedEdgeBlock
  rw [physical_observed_selected_permutation_state]
  simp_rw [physical_observed_selected_permutation]
  have he := physical_observed_selected_edge C k ω β retention ρ V hV j aux
    (physicalPermuteLabels τ R)
    (fun t => ((Fintype.card (PhysicalPermutations (Fin N) J ell) : ℝ)⁻¹ : ℂ) * F t)
    (physicalPermuteLabels σ s.1, s.2)
  have he' := congrArg (((Fintype.card (PhysicalPermutations (Fin N) J ell) : ℝ)⁻¹ : ℂ) * ·) he
  convert he'.trans ?_ using 1
  · congr 2
    funext o u
    split_ifs <;> rfl
  · by_cases ha : physicalListAdmissible (C j) aux (physicalPermuteLabels σ s.1)
        (physicalPermuteLabels τ R)
    · simp only [ha, if_true]
      rw [joint_raw_tensor_cutoff_mul B _
        (fun g c F s => physical_full_edge_raw_row_mul _ _ _ _ _ _ _ _ g c F s)]
      ring_nf
      rfl
    · simp only [ha, if_false, mul_zero]
end Physical
end Bounty
end
section
open Finset Filter
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_prime_grouped_disjoint_pool_comparison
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
    ∀ {G : Type u} [Fintype G] [DecidableEq G]
      {I : G → Type u} [∀ g, Fintype (I g)] [∀ g, DecidableEq (I g)],
    ∀ (P : G → Finset ℕ) (V : G → ℝ),
    Pairwise (fun g h => Disjoint (P g) (P h)) →
    (∀ g p, p ∈ P g → p.Prime ∧ Q < p) →
    (∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g) →
    (∀ g, v ≤ V g) →
    (∀ g p, p ∈ P g → Real.log p ≤ L ^ s) →
    (Fintype.card G : ℝ) ≤ a * Real.log L →
    (∀ g, ∃ a b : ℝ, P g = primeBand a b ∧ Real.exp (L ^ c) ≤ a ∧ 0 ≤ b) →
    ∀ (probes tails : ∀ g, Finset (I g)),
    (∀ g, Disjoint (probes g) (tails g)) →
    ∀ ell : ℕ,
    (∀ g, (probes g).card = m) → (∀ g, (tails g).card = ell) →
    ∀ r t : Finset G, Disjoint r t →
    ∀ active : Finset (Sigma I), activeᶜ = univ.sigma tails →
    ∀ ζ Θ : ℝ, |ζ| ≤ L ^ z →
    ∀ f g : (∀ g, I g → P g) → ℂ,
    (∀ a, finiteGroupSlotSymmetric a f) → (∀ a, finiteGroupSlotSymmetric a g) →
    let kept := fun U : Finset (Sigma I) => primeProductRetainedCells
      (fun i : U => P i.1.1) (fun i => V i.1.1) h ξ
    ‖cleanRawPairing (finiteProductWeight (fun a : Sigma I => physicalLabelLaw V a.1))
            (primeActivePhase (fun a : Sigma I => P a.1) active ζ Θ)
        (finiteGroupedTailTest (physicalLabelLaw V) tails f)
        (finiteGroupedTailTest (physicalLabelLaw V) tails g) -
      ∑ A ∈ cleanNonemptySubsets (r.sigma probes), ∑ B ∈ cleanNonemptySubsets (t.sigma probes),
        (-1 : ℂ) ^ (A.card + B.card) *
          cleanKernelPairing (finiteProductWeight (fun a : Sigma I => physicalLabelLaw V a.1))
            (primeAsymmetricComparisonKernel (fun a : Sigma I => P a.1) (fun a => V a.1)
              active Q h kept kept ζ Θ A B)
            (finiteGroupedTailTest (physicalLabelLaw V) tails f)
            (finiteGroupedTailTest (physicalLabelLaw V) tails g)‖ ≤
      (Real.sqrt (((ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ r.card) +
        Real.sqrt (((ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ t.card) +
        (3 : ℝ) ^ ((r.sigma probes).card + (t.sigma probes).card) * L ^ (-D)) *
        Real.sqrt (finiteWeightedEnergy (finiteProductWeight
          (fun g => finiteProductWeight (fun _ : I g => physicalLabelLaw V g))) f) *
        Real.sqrt (finiteWeightedEnergy (finiteProductWeight
          (fun g => finiteProductWeight (fun _ : I g => physicalLabelLaw V g))) g) := by
  intro κ s' A₀ q w x
  have hκ : 0 ≤ a * Real.log (primeFiberFactorBound v m) :=
    mul_nonneg ha (Real.log_nonneg (one_le_primeFiberFactorBound v m))
  filter_upwards [eventually_prime_grouped_actual_comparison.{u} hZ c
    (a * Real.log (primeFiberFactorBound v m)) (s + ε) z 1 D hc hκ
    (add_nonneg hs hε.le) hz hD,
    eventually_prime_subset_product_log_rpow a s ε m hs hε,
    eventually_gt_atTop (0 : ℝ), eventually_ge_atTop (1 / v)]
    with L hcomp hlogs hL hlarge
  intro Q h ξ G _ _ I _ _ P V hdisj hP hmass hV hlog hcard hband
    probes tails hpt ell hp ht r t hrt active hactive ζ Θ hζ f g hf hg kept
  have hVpos (g : G) : 0 < V g := hv.trans_le (hV g)
  have hVlower (g : G) : L ^ (-1 : ℝ) ≤ V g := by
    have hb := one_div_le_one_div_of_le (one_div_pos.mpr hv) hlarge
    have hb' : 1 / L ≤ v := by simpa only [one_div_one_div] using hb
    simpa only [Real.rpow_neg_one, one_div] using hb'.trans (hV g)
  have hprime (g : G) (p : ℕ) (hp : p ∈ P g) : p.Prime := (hP g p hp).1
  have hpos (g : G) (p : ℕ) (hp : p ∈ P g) : 0 < p := (hprime g p hp).pos
  have hm' (g : G) : (probes g).card ≤ m := (hp g).le
  apply hcomp P V hVpos hP hmass hVlower hband probes tails hpt m ell hm hp ht
    r t hrt active hactive ?_ ?_ ζ Θ hζ f g hf hg
  · intro U hU b
    rcases mem_union.mp hU with hU | hU
    · exact hlogs P r probes hm' hpos hlog hcard U
        ((clean_mem_nonempty_subsets _ _).mp hU).2 b
    · exact hlogs P t probes hm' hpos hlog hcard U
        ((clean_mem_nonempty_subsets _ _).mp hU).2 b
  · intro U hU n
    rcases mem_union.mp hU with hU | hU
    · exact prime_subset_physical_atom_rpow P V hprime hdisj r probes m hv hL hV hm'
        hcard U ((clean_mem_nonempty_subsets _ _).mp hU).2 n
    · exact prime_subset_physical_atom_rpow P V hprime hdisj t probes m hv hL hV hm'
        hcard U ((clean_mem_nonempty_subsets _ _).mp hU).2 n
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def pairSieveAvoidance (A B C D m : ℕ) (P : Finset ℕ)
    (rough banned : ℕ → Bool) : Finset (ℕ × ℕ) := by
  classical
  exact (pairSieveBaseBox A B C D m).filter
    (fun v => ∀ p ∈ P, ¬pairSieveBadEvent rough banned v p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_finite_pair_sieve_estimate :
    ∃ K : ℝ, 0 < K ∧ ∀ (A B C D m : ℕ) [NeZero m]
      (P : Finset ℕ) (rough banned : ℕ → Bool) {z : ℝ} {h : ℕ},
      A ≤ B → C ≤ D → 1 < z → 1 ≤ h → Even h →
      (∀ p ∈ P, p.Prime) → (∀ p ∈ P, 3 ≤ p) →
      (∀ p ∈ P, ¬p ∣ m) → (∀ p ∈ P, (p : ℝ) ≤ z) →
      |((pairSieveAvoidance A B C D m P rough banned).card : ℝ) -
        (((B : ℝ)-A)*((D : ℝ)-C)*(m.totient : ℝ)/(m : ℝ)^2) *
          ∏ p ∈ P, (1 - pairSieveDensity p (rough p) (banned p))| ≤
      ((((B : ℝ)-A)*((D : ℝ)-C)*(m.totient : ℝ)/(m : ℝ)^2) *
          ∏ p ∈ P, (1 - pairSieveDensity p (rough p) (banned p))) *
            K * Real.exp (-(h : ℝ)) +
        ((m : ℝ)*(z^(4*(h : ℝ)+2))^3 +
          (((B : ℝ)-A)+((D : ℝ)-C))*(z^(4*(h : ℝ)+2))^2) := by
  classical
  obtain ⟨C₀, hC₀, hshell⟩ := exists_finite_prime_reciprocal_shell_bound
  refine ⟨blockSieveModelErrorConstant (3*C₀) (2/9),
    block_sieve_model_error_constant_pos _ _, ?_⟩
  intro A B C D m hm P rough banned z h hAB hCD hz hh heven hP hP3 hPm hPz
  let g := fun p => pairSieveDensity p (rough p) (banned p)
  let M := ((B : ℝ)-A)*((D : ℝ)-C)*(m.totient : ℝ)/(m : ℝ)^2
  have hX : 0 ≤ (B : ℝ)-A := sub_nonneg.mpr (Nat.cast_le.mpr hAB)
  have hY : 0 ≤ (D : ℝ)-C := sub_nonneg.mpr (Nat.cast_le.mpr hCD)
  have hM : 0 ≤ M := by dsimp [M]; positivity
  have hg : ∀ p ∈ P, 0 ≤ g p ∧ g p ≤ 1-(2/9 : ℝ) := by
    intro p hp
    have hb := pair_sieve_density_bounds (hP3 p hp) (rough p) (banned p)
    exact ⟨hb.1, by norm_num; exact hb.2.1⟩
  have hs : ∀ w : ℝ, 1 < w →
      (∑ p ∈ P.filter (fun p : ℕ => w < (p : ℝ) ∧ (p : ℝ) ≤ w^2), g p) ≤ 3*C₀ := by
    intro w hw
    calc
      _ ≤ ∑ p ∈ P.filter (fun p : ℕ => w < (p : ℝ) ∧ (p : ℝ) ≤ w^2),
          3*(1/(p : ℝ)) := by
        apply sum_le_sum
        intro p hp
        simpa only [mul_one_div] using
          (pair_sieve_density_bounds (hP3 p (mem_filter.mp hp).1) (rough p) (banned p)).2.2
      _ = 3 * ∑ p ∈ P.filter (fun p : ℕ => w < (p : ℝ) ∧ (p : ℝ) ≤ w^2),
          1/(p : ℝ) := (mul_sum _ _ _).symm
      _ ≤ 3*C₀ := mul_le_mul_of_nonneg_left (hshell P hP w hw) (by norm_num)
  have hmoment : ∀ S ∈ P.powerset,
      (∑ _v ∈ (pairSieveBaseBox A B C D m).filter
          (fun v => ∀ p ∈ S, pairSieveBadEvent rough banned v p), (1 : ℝ)) =
        M * (∏ p ∈ S, g p) + pairSieveRemainder A B C D m rough banned (∏ p ∈ S, p) := by
    intro S hS
    simpa only [sum_const, nsmul_eq_mul, mul_one, pairSieveIntersection] using
      pair_sieve_exact_moment A B C D m rough banned S (fun p hp => hP p (mem_powerset.mp hS hp))
  have hbound := finite_prime_sieve_events P (pairSieveBaseBox A B C D m)
    (fun _ => (1 : ℝ)) (pairSieveBadEvent rough banned) g
    (pairSieveRemainder A B C D m rough banned) hz hM (by positivity) (by norm_num)
    hh heven hP hPz (fun _ _ => by norm_num) hg hs hmoment
  have herror := pair_sieve_remainder_sum_le A B C D m rough banned hAB hCD P hP hPm
    (z^(4*(h : ℝ)+2)) (Real.rpow_nonneg (zero_lt_one.trans hz).le _)
  simpa only [sum_const, nsmul_eq_mul, mul_one, pairSieveAvoidance] using
    hbound.trans (add_le_add le_rfl herror)
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Physical
variable {I K A H : Type*} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  (C : K → Fin N → Finset (Fin J)) (k : K → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (retention : I → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (hV : ∀ g, V g ≠ 0)
end Physical
end Bounty
end
section
namespace Bounty
end Bounty
end
section
namespace Bounty
section Full
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} [∀ g, DecidableEq (P g)]
  (n : (g : Fin N) → P g → ℕ) {M : Fin N → ℕ}
  (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*)
  (Δ D : ∀ k c, A k c → Fin N → ℤ)
  (steps : List (Option (J ⊕ K))) (x : FullMixedLedgerState n (M := M) B)
  (p : FullMixedLedgerPath n S B A Δ D steps x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_path_local_freshness_iff :
    (∀ i : Fin steps.length,
      let e := finiteEventPathOccurrence
        (fun tag (s : FullMixedLedgerState n (M := M) B) =>
          FullPermutationMixedEvent n S B A Δ D tag s.2)
        (fullMixedLedgerTarget n S B A Δ D) steps x p i
      FullMixedLocalBirthAvoids n S B A Δ D e.1.1 (steps.get i) e.1.2 e.2 ∧
        FullMixedLocalBirthDistinct n S B A Δ D (steps.get i) e.1.2 e.2) ↔
    ((∀ (a : FullMixedBirthAddress S B steps) (z : (g : Fin N) × P g),
        fullMixedLedgerPathBirthLabel n S B A Δ D steps x p a = some z →
        z.2 ∉ (finiteEventPathOccurrence
          (fun tag (s : FullMixedLedgerState n (M := M) B) =>
            FullPermutationMixedEvent n S B A Δ D tag s.2)
          (fullMixedLedgerTarget n S B A Δ D) steps x p a.1).1.1 z.1) ∧
      (∀ (a b : FullMixedBirthAddress S B steps) z, a.1.val = b.1.val →
        fullMixedLedgerPathBirthLabel n S B A Δ D steps x p a = some z →
        fullMixedLedgerPathBirthLabel n S B A Δ D steps x p b = some z → a = b)) := by
  constructor
  · intro h
    constructor
    · rintro ⟨i, a⟩ z hz
      exact (h i).1 a z hz
    · rintro ⟨i, a⟩ ⟨j, b⟩ z hij ha hb
      have heq : i = j := Fin.ext hij
      subst j
      exact congrArg (Sigma.mk i) ((h i).2 a b z ha hb)
  · rintro ⟨ha, hd⟩ i
    constructor
    · intro a z hz
      exact ha ⟨i, a⟩ z hz
    · intro a b z haz hbz
      have heq := hd ⟨i, a⟩ ⟨i, b⟩ z rfl haz hbz
      exact eq_of_heq (Sigma.mk.inj_iff.mp heq).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_path_local_freshness_global_iff
    (ω : ∀ k c, A k c → ℝ) (μ : (g : Fin N) → P g → ℝ)
    (q : J → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
    (hx : FullMixedLedgerCovers n B x)
    (hp : finiteEventPathWeight
      (fun tag (s : FullMixedLedgerState n (M := M) B) =>
        FullPermutationMixedEvent n S B A Δ D tag s.2)
      (fullMixedLedgerTarget n S B A Δ D)
      (fun tag s => fullPermutationMixedEventWeight n S B A Δ D ω μ q ρ V tag s.2)
      steps x p ≠ 0) :
    (∀ i : Fin steps.length,
      let e := finiteEventPathOccurrence
        (fun tag (s : FullMixedLedgerState n (M := M) B) =>
          FullPermutationMixedEvent n S B A Δ D tag s.2)
        (fullMixedLedgerTarget n S B A Δ D) steps x p i
      FullMixedLocalBirthAvoids n S B A Δ D e.1.1 (steps.get i) e.1.2 e.2 ∧
        FullMixedLocalBirthDistinct n S B A Δ D (steps.get i) e.1.2 e.2) ↔
    ((∀ (a : FullMixedBirthAddress S B steps) (z : (g : Fin N) × P g),
        fullMixedLedgerPathBirthLabel n S B A Δ D steps x p a = some z → z.2 ∉ x.1 z.1) ∧
      (∀ (a b : FullMixedBirthAddress S B steps) z,
        fullMixedLedgerPathBirthLabel n S B A Δ D steps x p a = some z →
        fullMixedLedgerPathBirthLabel n S B A Δ D steps x p b = some z → a = b)) :=
  (full_mixed_path_local_freshness_iff n S B A Δ D steps x p).trans
    (full_mixed_birth_freshness_iff n S B A Δ D ω μ q ρ V steps x p hx hp)
end Full
end Bounty
end
section
open Finset Classical
namespace Bounty
section Factor
variable {N J ell B : ℕ} {P : Fin N → Finset ℕ}
    [∀ g, ∀ p : ↥(P g), NeZero p.val]
    (C : Fin N → Finset (Fin J)) (k : ℤ)
    (Θ : ((g : Fin N) → Fin (J + ell) → ↥(P g)) →
      ((g : Fin N) → Fin (J + ell) → ↥(P g)) → PhysicalAuxLabels P C → ℂ)
end Factor
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem int_finset_card_le_real_span (F : Finset ℤ) {a b : ℝ} (hab : a ≤ b)
    (hF : ∀ k ∈ F, a ≤ (k : ℝ) ∧ (k : ℝ) ≤ b) : (F.card : ℝ) ≤ b-a+1 := by
  classical
  by_cases hne : F.Nonempty
  · let lo := F.min' hne
    let hi := F.max' hne
    have hlohi : lo ≤ hi := F.min'_le_max' hne
    have hsub : F ⊆ Icc lo hi := fun k hk => mem_Icc.mpr ⟨F.min'_le k hk, F.le_max' k hk⟩
    have hc : (F.card : ℤ) ≤ (Icc lo hi).card := Int.ofNat_le.mpr (card_le_card hsub)
    rw [Int.card_Icc_of_le (a := lo) (b := hi) (by omega)] at hc
    have hcR : (F.card : ℝ) ≤ (hi : ℝ)+1-(lo : ℝ) := by exact_mod_cast hc
    have hlo := (hF lo (F.min'_mem hne)).1
    have hhi := (hF hi (F.max'_mem hne)).2
    linarith
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero]
    linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem logarithmic_cell_indices_card_dyad {δ Y : ℝ} (hδ : 0 < δ) (hY : 0 < Y)
    (F : Finset ℕ) (hF : ∀ n ∈ F, Y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*Y) :
    ((logarithmicCellIndices δ F).card : ℝ) ≤ Real.log 2/δ+2 := by
  have hlogY : Real.log Y ≤ Real.log (2*Y) := Real.log_le_log hY (by linarith)
  have hspan : Real.log Y/δ-1 ≤ Real.log (2*Y)/δ := by
    have := div_le_div_of_nonneg_right hlogY hδ.le
    linarith
  have hindices : ∀ k ∈ logarithmicCellIndices δ F,
      Real.log Y/δ-1 ≤ (k : ℝ) ∧ (k : ℝ) ≤ Real.log (2*Y)/δ := by
    intro k hk
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
    have hnR : 0 < (n : ℝ) := hY.trans_le (hF n hn).1
    have hb := logarithmic_cell_index_bounds hδ n
    have hlo := Real.log_le_log hY (hF n hn).1
    have hhi := Real.log_le_log hnR (hF n hn).2
    constructor
    · have hh : Real.log Y/δ ≤ (logarithmicCellIndex δ n : ℝ)+1 :=
        (div_le_iff₀ hδ).mpr (hlo.trans hb.2)
      linarith
    · exact ((le_div_iff₀ hδ).mpr (hb.1.le.trans hhi))
  have h := int_finset_card_le_real_span (logarithmicCellIndices δ F) hspan hindices
  rw [Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) hY.ne'] at h
  convert h using 1
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem logarithmic_cell_base_lower {a L δ : ℝ} (hδ : 0 < δ)
    (hsmall : δ ≤ a*L/2) {n : ℕ} (hn : Real.exp (a*L) ≤ (n : ℝ)) :
    Real.exp ((a/2)*L) ≤ logarithmicCellBase δ (logarithmicCellIndex δ n) := by
  have hnR : 0 < (n : ℝ) := (Real.exp_pos _).trans_le hn
  have hlog := Real.log_le_log (Real.exp_pos (a*L)) hn
  rw [Real.log_exp] at hlog
  have hb := (logarithmic_cell_index_bounds hδ n).2
  apply Real.exp_le_exp.mpr
  nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_logarithmic_cell_dyad_bounds {a S : ℝ} (ha : 0 < a) (hS : 0 ≤ S) :
    ∀ᶠ L : ℝ in atTop, 0 < L ∧ ∀ Y : ℝ, Real.exp (a*L) ≤ Y →
      ∀ F : Finset ℕ, (∀ n ∈ F, Y ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2*Y) →
        ((logarithmicCellIndices (L^(-S)) F).card : ℝ) ≤ L^(S+1) ∧
        ∀ k ∈ logarithmicCellIndices (L^(-S)) F,
          Real.exp ((a/2)*L) ≤ logarithmicCellBase (L^(-S)) k := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (2/a),
    eventually_ge_atTop (Real.log 2+2)] with L hL1 hLa hLc
  have hL : 0 < L := zero_lt_one.trans_le hL1
  refine ⟨hL, ?_⟩
  intro Y hY F hF
  have hY0 : 0 < Y := (Real.exp_pos _).trans_le hY
  have hδ : 0 < L^(-S) := Real.rpow_pos_of_pos hL _
  have hδ1 : L^(-S) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  have hsmall : L^(-S) ≤ a*L/2 := by
    have hh := (div_le_iff₀ ha).mp hLa
    nlinarith
  constructor
  · have hc := logarithmic_cell_indices_card_dyad hδ hY0 F hF
    have hpow : 1 ≤ L^S := Real.one_le_rpow hL1 hS
    have hdiv : Real.log 2/L^(-S) = Real.log 2*L^S := by rw [Real.rpow_neg hL.le]; field_simp
    rw [hdiv] at hc
    calc
      _ ≤ Real.log 2*L^S+2 := hc
      _ ≤ (Real.log 2+2)*L^S := by nlinarith
      _ ≤ L*L^S := mul_le_mul_of_nonneg_right hLc (by positivity)
      _ = L^(S+1) := by rw [Real.rpow_add hL, Real.rpow_one]; ring
  · intro k hk
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hk
    exact logarithmic_cell_base_lower hδ hsmall (hY.trans (hF n hn).1)
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem logarithmic_cell_subset_interval {δ : ℝ} (hδ : 0 < δ) {m n : ℕ} {k : ℤ}
    (hk : k ∈ logarithmicCellIndices δ (Ioc m n))
    (hleft : k ≠ logarithmicCellIndex δ (m+1)) (hright : k ≠ logarithmicCellIndex δ n) :
    logarithmicCellSet δ k ⊆ Ioc m n := by
  obtain ⟨i, hi, hik⟩ := mem_image.mp hk
  have hi0 : 0 < i := lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hi).1
  have hiC := (mem_logarithmic_cell_iff hδ hi0 k).mpr hik
  intro j hj
  obtain ⟨hjlo, hjhi⟩ := mem_Ioc.mp hj
  obtain ⟨hilo, hihi⟩ := mem_Ioc.mp hiC
  obtain ⟨hmi, hin⟩ := mem_Ioc.mp hi
  apply mem_Ioc.mpr
  constructor
  · by_contra h
    have hmC : m+1 ∈ logarithmicCellSet δ k := mem_Ioc.mpr ⟨by omega, by omega⟩
    exact hleft ((mem_logarithmic_cell_iff hδ (by omega) k).mp hmC).symm
  · by_contra h
    have hn0 : 0 < n := by omega
    have hnC : n ∈ logarithmicCellSet δ k := mem_Ioc.mpr ⟨by omega, by omega⟩
    exact hright ((mem_logarithmic_cell_iff hδ hn0 k).mp hnC).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem logarithmic_interval_cancellation_bound {δ : ℝ} (hδ : 0 < δ)
    (m n : ℕ) (g : ℕ → ℂ) {M : ℝ} (hM : 0 ≤ M)
    (hzero : ∀ k ∈ logarithmicCellIndices δ (Ioc m n), ∑ i ∈ logarithmicCellSet δ k, g i = 0)
    (hmass : ∀ k ∈ logarithmicCellIndices δ (Ioc m n),
      (∑ i ∈ logarithmicCellSet δ k, ‖g i‖) ≤ M) :
    ‖∑ i ∈ Ioc m n, g i‖ ≤ 2*M := by
  classical
  let K := logarithmicCellIndices δ (Ioc m n)
  let B := K.filter (fun k => ¬logarithmicCellSet δ k ⊆ Ioc m n)
  let f := fun k => ∑ i ∈ (Ioc m n).filter (fun i => logarithmicCellIndex δ i = k), g i
  have hBK : B ⊆ K := filter_subset _ _
  have hBpair : B ⊆ {logarithmicCellIndex δ (m+1), logarithmicCellIndex δ n} := by
    intro k hk
    obtain ⟨hkK, hknot⟩ := mem_filter.mp hk
    by_contra h
    have hneq : k ≠ logarithmicCellIndex δ (m+1) ∧ k ≠ logarithmicCellIndex δ n := by
      simpa only [mem_insert, mem_singleton, not_or] using h
    exact hknot (logarithmic_cell_subset_interval hδ hkK hneq.1 hneq.2)
  have hBcard : B.card ≤ 2 := (card_le_card hBpair).trans (by
    apply (card_insert_le _ _).trans
    simp only [card_singleton, Nat.le_refl])
  have hfzero : ∀ k ∈ K, k ∉ B → f k = 0 := by
    intro k hk hnot
    have hsub : logarithmicCellSet δ k ⊆ Ioc m n := by
      by_contra h
      exact hnot (mem_filter.mpr ⟨hk, h⟩)
    have heq : (Ioc m n).filter (fun i => logarithmicCellIndex δ i = k) = logarithmicCellSet δ k := by
      ext i
      constructor
      · intro hi
        obtain ⟨hiI, hiK⟩ := mem_filter.mp hi
        exact (mem_logarithmic_cell_iff hδ
          (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hiI).1) k).mpr hiK
      · intro hi
        exact mem_filter.mpr ⟨hsub hi, (mem_logarithmic_cell_iff hδ (logarithmic_cell_pos hi) k).mp hi⟩
    dsimp [f]
    rw [heq]
    exact hzero k hk
  have hsum : (∑ i ∈ Ioc m n, g i) = ∑ k ∈ B, f k := by
    rw [← sum_logarithmic_cell_fibers δ (Ioc m n) g]
    exact (sum_subset hBK hfzero).symm
  rw [hsum]
  calc
    _ ≤ ∑ k ∈ B, ‖f k‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ B, M := by
      apply sum_le_sum
      intro k hk
      apply (norm_sum_le _ _).trans
      apply le_trans _ (hmass k (hBK hk))
      apply sum_le_sum_of_subset_of_nonneg
      · intro i hi
        obtain ⟨hiI, hiK⟩ := mem_filter.mp hi
        exact (mem_logarithmic_cell_iff hδ
          (lt_of_le_of_lt (Nat.zero_le _) (mem_Ioc.mp hiI).1) k).mpr hiK
      · intro i _ _
        exact norm_nonneg _
    _ = (B.card : ℝ)*M := by simp only [sum_const, nsmul_eq_mul]
    _ ≤ 2*M := mul_le_mul_of_nonneg_right (by exact_mod_cast hBcard) hM
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coprime_of_small_prime_avoidance {n r : ℕ} {W : ℝ}
    (hr : 0 < r) (hrW : (r : ℝ) ≤ W)
    (havoid : ∀ p ∈ primeBand 0 W, ¬p ∣ n) : n.Coprime r := by
  apply Nat.coprime_of_dvd'
  intro p hp hpn hpr
  have hpW : (p : ℝ) ≤ W := (Nat.cast_le.mpr (Nat.le_of_dvd hr hpr)).trans hrW
  have hW : 0 ≤ W := (Nat.cast_nonneg r).trans hrW
  have hpm : p ∈ primeBand 0 W := (mem_primeBand_iff le_rfl hW p).mpr
    ⟨hp, Nat.cast_pos.mpr hp.pos, hpW⟩
  exact False.elim (havoid p hpm hpn)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_logarithmic_proxy_principal_identity (L S : ℝ) {n r : ℕ}
    (hr : 0 < r) (hrW : (r : ℝ) ≤ Real.exp (Real.sqrt L))
    (hnW : Real.exp (Real.sqrt L) < (n : ℝ)) :
    (((if n.Prime then 1 else 0 : ℝ)-primeLogarithmicProxy L S n : ℝ) : ℂ)*
      (1 : DirichletCharacter ℂ r) (n : ZMod r) =
    (((if n.Prime then 1 else 0 : ℝ)-primeLogarithmicProxy L S n : ℝ) : ℂ) := by
  by_cases hp : n.Prime
  · have hcop : n.Coprime r := hp.coprime_iff_not_dvd.mpr (by
      intro hnr
      have hnrR := (Nat.cast_le.mpr (Nat.le_of_dvd hr hnr)).trans hrW
      exact (not_lt_of_ge hnrR) hnW)
    rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr hcop), mul_one]
  · by_cases hz : primeLogarithmicProxy L S n = 0
    · simp only [if_neg hp, hz, sub_zero, Complex.ofReal_zero, zero_mul]
    · have hcop : n.Coprime r := coprime_of_small_prime_avoidance hr hrW
        (prime_cell_proxy_avoids_small_primes hz)
      rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime _ _).mpr hcop), mul_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_prime_logarithmic_proxy_principal_identity {a : ℝ}
    (ha : 0 < a) (S T : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ n : ℕ, Real.exp (a*L) ≤ (n : ℝ) →
      ∀ r : ℕ, 0 < r → (r : ℝ) ≤ L^T →
        (((if n.Prime then 1 else 0 : ℝ)-primeLogarithmicProxy L S n : ℝ) : ℂ)*
          (1 : DirichletCharacter ℂ r) (n : ZMod r) =
        (((if n.Prime then 1 else 0 : ℝ)-primeLogarithmicProxy L S n : ℝ) : ℂ) := by
  have ha2 : 0 < a/2 := by positivity
  filter_upwards [eventually_rpow_le_exp_sqrt T, eventually_sqrt_le_dyadic_scale ha2 0,
    eventually_gt_atTop (0 : ℝ)] with L hmod hsqrt hL
  intro n hn r hr hrT
  apply prime_logarithmic_proxy_principal_identity L S hr (hrT.trans hmod)
  apply lt_of_lt_of_le _ hn
  apply Real.exp_lt_exp.mpr
  simp only [pow_zero, div_one] at hsqrt
  nlinarith
end Bounty
end
section
open Finset Classical
namespace Bounty
section Product
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*}
    (n : (g : Fin N) → P g → ℕ) {M : Fin N → ℕ}
    (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*)
    (Δ D : ∀ k c, A k c → Fin N → ℤ)
    (steps : List (Option (J ⊕ K)))
    (initial : (g : Fin N) → Finset (P g))
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (p : FullPermutationMixedPath n S B A Δ D steps x)
end Product
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def exponentialRoughTest (γ L : ℝ) (n : ℕ) : Prop :=
  ∀ p ∈ n.primeFactors, Real.exp (γ*L) < (p : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def roughTestIndicator (γ L : ℝ) (n : ℕ) : ℝ := by
  classical
  exact if exponentialRoughTest γ L n then 1 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def roughTestCellProxyCoefficient (γ L S Y : ℝ) : ℝ :=
  ((roughBand Y (Real.exp (L^(-S))*Y) (Real.exp (γ*L))).card : ℝ) /
    (roughBand Y (Real.exp (L^(-S))*Y) (Real.exp (Real.sqrt L))).card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def roughTestCellProxy (γ L S Y : ℝ) (n : ℕ) : ℝ :=
  if n ∈ roughBand Y (Real.exp (L^(-S))*Y) (Real.exp (Real.sqrt L)) then
    roughTestCellProxyCoefficient γ L S Y else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def roughTestLogarithmicProxy (γ L S : ℝ) (n : ℕ) : ℝ :=
  roughTestCellProxy γ L S (logarithmicCellBase (L^(-S)) (logarithmicCellIndex (L^(-S)) n)) n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rough_band_subset_of_cutoff {A B W z : ℝ} (hWz : W ≤ z) :
    roughBand A B z ⊆ roughBand A B W := by
  intro n hn
  obtain ⟨hnI, hnrough⟩ := mem_filter.mp hn
  exact mem_filter.mpr ⟨hnI, fun p hp => hWz.trans_lt (hnrough p hp)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rough_test_cell_coefficient_bounds {γ L S Y : ℝ}
    (hcut : Real.sqrt L ≤ γ*L) :
    0 ≤ roughTestCellProxyCoefficient γ L S Y ∧ roughTestCellProxyCoefficient γ L S Y ≤ 1 := by
  let I := roughBand Y (Real.exp (L^(-S))*Y) (Real.exp (γ*L))
  let R := roughBand Y (Real.exp (L^(-S))*Y) (Real.exp (Real.sqrt L))
  have hIR : I ⊆ R := rough_band_subset_of_cutoff (Real.exp_le_exp.mpr hcut)
  by_cases hR : R.card = 0
  · have hI : I.card = 0 := Nat.eq_zero_of_le_zero (hR ▸ card_le_card hIR)
    change 0 ≤ (I.card : ℝ)/(R.card : ℝ) ∧ (I.card : ℝ)/(R.card : ℝ) ≤ 1
    simp only [hR, hI, Nat.cast_zero, div_zero, le_refl, zero_le_one, and_self]
  · have h := finite_cell_count_proxy R I hIR (Nat.pos_of_ne_zero hR)
    exact ⟨h.1, h.2.1⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rough_test_cell_proxy_nonneg (γ L S Y : ℝ) (n : ℕ) :
    0 ≤ roughTestCellProxy γ L S Y n := by
  unfold roughTestCellProxy roughTestCellProxyCoefficient
  split <;> positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rough_test_cell_proxy_bounds {γ L S Y : ℝ} (hcut : Real.sqrt L ≤ γ*L) (n : ℕ) :
    0 ≤ roughTestCellProxy γ L S Y n ∧ roughTestCellProxy γ L S Y n ≤ 1 := by
  unfold roughTestCellProxy
  split
  · exact rough_test_cell_coefficient_bounds hcut
  · exact ⟨le_rfl, zero_le_one⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_rough_test_proxy_cutoff {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ L : ℝ in atTop, Real.sqrt L ≤ γ*L := by
  simpa only [pow_zero, div_one] using eventually_sqrt_le_dyadic_scale hγ 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rough_test_cell_proxy_ne_zero_mem {γ L S Y : ℝ} {n : ℕ}
    (h : roughTestCellProxy γ L S Y n ≠ 0) :
    n ∈ roughBand Y (Real.exp (L^(-S))*Y) (Real.exp (Real.sqrt L)) := by
  by_contra hn
  exact h (by simp only [roughTestCellProxy, if_neg hn])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rough_band_avoids_small_primes {A B W : ℝ} {n : ℕ} (hn : n ∈ roughBand A B W) :
    ∀ p ∈ primeBand 0 W, ¬p ∣ n := by
  intro p hp hpn
  have hpf : p ∈ n.primeFactors := Nat.mem_primeFactors.mpr
    ⟨(mem_filter.mp hp).2, hpn, (roughBand_pos hn).ne'⟩
  have hlarge := (mem_filter.mp hn).2 p hpf
  have hW : 0 ≤ W := by
    have hfloor : 0 < ⌊W⌋₊ := ((mem_filter.mp hp).2.pos).trans_le (mem_Ioc.mp (mem_filter.mp hp).1).2
    have hh : 1 ≤ W := Nat.floor_pos.mp hfloor
    linarith
  have hsmall : (p : ℝ) ≤ W := (Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp hp).1).2).trans
    (Nat.floor_le hW)
  exact (not_lt_of_ge hsmall) hlarge
section
variable
  {γ L S Y : ℝ}
  (hR : 0 < (roughBand Y (Real.exp (L^(-S))*Y) (Real.exp (Real.sqrt L))).card)
include γ L S Y hR
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rough_test_cell_proxy_count_match  :
    (∑ n ∈ Ioc ⌊Y⌋₊ ⌊Real.exp (L^(-S))*Y⌋₊, roughTestCellProxy γ L S Y n) =
      ((roughBand Y (Real.exp (L^(-S))*Y) (Real.exp (γ*L))).card : ℝ) := by
  classical
  have hsubset : roughBand Y (Real.exp (L^(-S))*Y) (Real.exp (Real.sqrt L)) ⊆
      Ioc ⌊Y⌋₊ ⌊Real.exp (L^(-S))*Y⌋₊ := fun _ hn => (mem_filter.mp hn).1
  rw [← sum_subset hsubset (fun n _ hn => by simp only [roughTestCellProxy, if_neg hn])]
  trans ∑ _n ∈ roughBand Y (Real.exp (L^(-S))*Y) (Real.exp (Real.sqrt L)),
    roughTestCellProxyCoefficient γ L S Y
  · exact sum_congr rfl (fun n hn => by simp only [roughTestCellProxy, if_pos hn])
  simp only [sum_const, nsmul_eq_mul]
  unfold roughTestCellProxyCoefficient
  have hcard : ((roughBand Y (Real.exp (L^(-S))*Y) (Real.exp (Real.sqrt L))).card : ℝ) ≠ 0 :=
    (Nat.cast_pos.mpr hR).ne'
  field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rough_test_cell_proxy_full_cell_zero_sum  :
    (∑ n ∈ Ioc ⌊Y⌋₊ ⌊Real.exp (L^(-S))*Y⌋₊,
      (roughTestIndicator γ L n-roughTestCellProxy γ L S Y n)) = 0 := by
  classical
  rw [sum_sub_distrib, rough_test_cell_proxy_count_match hR]
  simp only [roughTestIndicator, sum_boole]
  apply sub_eq_zero.mpr
  congr 2
  ext i
  constructor
  · intro hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2⟩
  · intro hi
    exact mem_filter.mpr ⟨(mem_filter.mp hi).1, (mem_filter.mp hi).2⟩
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rough_test_logarithmic_proxy_eq_on_cell {γ L S : ℝ} (hL : 0 < L) {k : ℤ} {n : ℕ}
    (hn : n ∈ logarithmicCellSet (L^(-S)) k) :
    roughTestLogarithmicProxy γ L S n = roughTestCellProxy γ L S (logarithmicCellBase (L^(-S)) k) n := by
  unfold roughTestLogarithmicProxy
  rw [(mem_logarithmic_cell_iff (by positivity) (logarithmic_cell_pos hn) k).mp hn]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_rough_test_logarithmic_proxy_bounds {γ : ℝ} (hγ : 0 < γ) :
    ∀ᶠ L : ℝ in atTop, ∀ S : ℝ, ∀ n : ℕ,
      0 ≤ roughTestLogarithmicProxy γ L S n ∧ roughTestLogarithmicProxy γ L S n ≤ 1 ∧
      |roughTestIndicator γ L n-roughTestLogarithmicProxy γ L S n| ≤ 1 := by
  classical
  filter_upwards [eventually_rough_test_proxy_cutoff hγ] with L hcut
  intro S n
  have hv := rough_test_cell_proxy_bounds (S := S)
    (Y := logarithmicCellBase (L^(-S)) (logarithmicCellIndex (L^(-S)) n)) hcut n
  change 0 ≤ roughTestLogarithmicProxy γ L S n ∧ roughTestLogarithmicProxy γ L S n ≤ 1 at hv
  refine ⟨hv.1, hv.2, ?_⟩
  unfold roughTestIndicator
  split <;> rw [abs_le] <;> constructor <;> linarith [hv.1, hv.2]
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
    (steps : List (Option (J ⊕ K)))
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
section Ghost
variable (j : J) (sk : CoupledGhostSkeleton M B s) (births : CoupledGhostSamples M B s sk)
    (tail : FullPermutationMixedPath n S B A Δ D steps
      (fullPermutationMixedEventTarget n S B A Δ D (some (.inl j)) s ((fullPermutationGhostBirthEquiv n S B A Δ D s j).symm ⟨sk, births⟩)))
    (code : BirthForestCode (Fintype.card (FullMixedBirthAddress S B (some (.inl j) :: steps))))
end Ghost
section Edge
variable (k : K) (sk : FullActiveEdgeSkeleton n (S k) B (A k) (Δ k) (D k) s) (fresh : FullActiveEdgeSamples n (S k) B (A k) (Δ k) (D k) s sk)
    (tail : FullPermutationMixedPath n S B A Δ D steps
      (fullPermutationMixedEventTarget n S B A Δ D (some (.inr k)) s ((fullPermutationEdgeBirthEquiv (J := J) n S B A Δ D s k).symm ⟨sk, fresh⟩)))
    (code : BirthForestCode (Fintype.card (FullMixedBirthAddress S B (some (.inr k) :: steps))))
end Edge
end Full
end Bounty
end
section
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
end Ghost
section Edge
variable (k : K) (htag : steps.get u = some (.inr k))
    (sk : FullActiveEdgeSkeleton n (S k) B (A k) (Δ k) (D k) s) (fresh : FullActiveEdgeSamples n (S k) B (A k) (Δ k) (D k) s sk)
end Edge
end Full
end Bounty
end
section
open Classical
namespace Bounty
section History
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} {M : Fin N → ℕ}
    (n : ∀ g, P g → ℕ) (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*)
    (Δ D : ∀ k c, A k c → Fin N → ℤ)
    (steps : List (Option (J ⊕ K)))
end History
end Bounty
end
section
namespace Bounty
section Local
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} {M : Fin N → ℕ}
    (n : ∀ g, P g → ℕ) (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*)
    (Δ D : ∀ k c, A k c → Fin N → ℤ)
    (steps : List (Option (J ⊕ K))) (u : Fin steps.length)
    (tag : Option (J ⊕ K)) (htag : steps.get u = tag)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullPermutationMixedEvent n S B A Δ D tag s)
    (history : Fin (Fintype.card (FullMixedBirthAddress S B steps)) → Option (Sigma P))
end Local
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem owner_sample_stage_sum {N m L : ℕ} {α Z : Type*} [Fintype Z]
    (embed : Fin m → Fin N) (hstrict : StrictMono embed)
    (owner : Fin N → Fin L) (hmono : Monotone owner) (u : Fin L)
    (howner : ∀ j, owner (embed j) = u) (code : BirthForestCode N)
    (values : Z → Fin N → Option α) (history : Fin N → Option α)
    (localValues : Z → Fin m → α)
    (hcover : ∀ z i, (values z i).isSome = true ∧ owner i = u ↔ i ∈ Set.range embed)
    (hother : ∀ z i, owner i ≠ u → values z i = history i)
    (hlocal : ∀ z j, values z (embed j) = some (localValues z j)) (F : Z → ℝ) :
    (∑ z, if birthForestStageCondition owner u (values z) code then F z else 0) =
      if birthForestStageSupport owner u (ownerSampleSupport embed owner u history) code then
        ∑ z, if birthForestEqualValues (restrictedBirthCode embed code) (localValues z) ∧
          birthLabelsAnchored (fun j => (restrictedBirthAnchors embed code history j).join) (localValues z)
          then F z else 0
      else 0 := by
  by_cases hs : birthForestStageSupport owner u (ownerSampleSupport embed owner u history) code
  · rw [if_pos hs]
    apply sum_congr rfl
    intro z _
    rw [owner_sample_stage_iff embed hstrict owner hmono u howner code
      (values z) history (localValues z) (hcover z) (hother z) (hlocal z)]
    simp only [hs, true_and]
  · rw [if_neg hs]
    apply sum_eq_zero
    intro z _
    rw [owner_sample_stage_iff embed hstrict owner hmono u howner code
      (values z) history (localValues z) (hcover z) (hother z) (hlocal z)]
    simp only [hs, false_and, if_false]
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem owner_supported_selected_fiber_card
    {G : Type*} [Fintype G] [DecidableEq G] (I : G → Type*) [∀ g, Fintype (I g)]
    {m N L : ℕ} {α : Type*} (ord : Fin m ≃ Sigma I) (f : Sigma I ↪ Fin N)
    (owner : Fin N → Fin L) (u : Fin L) (group : Fin N → G)
    (howner : ∀ i, owner (f i) = u) (hgroup : ∀ i, group (f i) = i.1)
    (code : BirthForestCode N) (history : Fin N → Option α)
    (hs : birthForestStageSupport owner u (ownerSampleSupport (f ∘ ord) owner u history) code)
    (g : G) :
    (univ.filter (fun i : I g => code (f ⟨g, i⟩) ≠ none)).card =
      (univ.filter (fun i => owner i = u ∧ group i = g ∧ code i ≠ none)).card := by
  apply selected_fiber_card f (fun i => owner i = u) (fun i => code i ≠ none) group howner hgroup
  intro i hi hc
  have hp := birth_forest_stage_support_children owner u _ code hs i hi hc
  obtain ⟨j, hj⟩ := owner_sample_support_cover (f ∘ ord) owner u history i hp hi
  exact ⟨ord j, hj⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem grouped_join_restricted_forest_cost_eq
    {G : Type*} [Fintype G] [DecidableEq G] (I : G → Type*) [∀ g, Fintype (I g)]
    {m N : ℕ} {α : Type*} (ord : Fin m ≃ Sigma I) (f : Sigma I → Fin N)
    (code : BirthForestCode N) (history : Fin N → Option α) (root atom : G → ℝ) (d : G → ℕ)
    (hvalid : ∀ j, restrictedBirthAnchors (f ∘ ord) code history j ≠ some none)
    (hd : ∀ g, (univ.filter (fun i : I g => code (f ⟨g, i⟩) ≠ none)).card = d g) :
    (∏ j, match restrictedBirthCode (f ∘ ord) code j with
      | some _ => atom (ord j).1
      | none => match (restrictedBirthAnchors (f ∘ ord) code history j).join with
        | none => root (ord j).1 | some _ => atom (ord j).1) =
      ∏ g, atom g ^ d g * root g ^ (Fintype.card (I g) - d g) := by
  apply grouped_forest_cost_eq I ord (restrictedBirthCode (f ∘ ord) code)
    (fun j => (restrictedBirthAnchors (f ∘ ord) code history j).join) root atom d
  intro g
  have he : (univ.filter (fun i : I g =>
      restrictedBirthCode (f ∘ ord) code (ord.symm ⟨g, i⟩) ≠ none ∨
      (restrictedBirthAnchors (f ∘ ord) code history (ord.symm ⟨g, i⟩)).join ≠ none)) =
      univ.filter (fun i : I g => code (f ⟨g, i⟩) ≠ none) := by
    ext i
    simp only [mem_filter, mem_univ, true_and, restricted_join_selected_iff _ _ _ hvalid,
      Function.comp_apply]
    exact Iff.of_eq (congrArg (fun k => code (f k) ≠ none) (ord.apply_symm_apply ⟨g, i⟩))
  rw [he]
  exact hd g
end Bounty
end
section
open Finset Classical
namespace Bounty
section Local
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} {M : Fin N → ℕ}
    (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
    (steps : List (Option (J ⊕ K)))
    (code : BirthForestCode (Fintype.card (FullMixedBirthAddress S B steps)))
    (θ : (Fin (Fintype.card (FullMixedBirthAddress S B steps)) ×
      Fin (Fintype.card (FullMixedBirthAddress S B steps))) → ℝ)
    (encode : ((g : Fin N) × P g) → ℤ) (i : Fin steps.length)
    (hi : i ∉ fullMixedBirthAffectedOperations S B steps code)
end Local
section Stage
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*}
    [∀ g, Fintype (P g)] [∀ g, DecidableEq (P g)]
    (n : (g : Fin N) → P g → ℕ) [∀ g p, NeZero (n g p)]
    {M : Fin N → ℕ} (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*) [∀ k c, Fintype (A k c)]
    (Δ D : ∀ k c, A k c → Fin N → ℤ)
    (ω : ∀ k c, A k c → ℝ) (μ : (g : Fin N) → P g → ℝ)
    (q : J → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
    (steps : List (Option (J ⊕ K)))
    (residual : ∀ (tag : Option (J ⊕ K)) s, FullPermutationMixedEvent n S B A Δ D tag s → ℂ)
    (initial : (g : Fin N) → Finset (P g))
    (code : BirthForestCode (Fintype.card (FullMixedBirthAddress S B steps)))
    (θ : (Fin (Fintype.card (FullMixedBirthAddress S B steps)) ×
      Fin (Fintype.card (FullMixedBirthAddress S B steps))) → ℝ)
    (encode : ((g : Fin N) × P g) → ℤ) (i : Fin steps.length)
    (hi : i ∉ fullMixedBirthAffectedOperations S B steps code)
end Stage
end Bounty
end
section
open Finset Classical
namespace Bounty
section
variable {S G : Type*} [Fintype S] [DecidableEq S] [Fintype G] [DecidableEq G]
  {Ps : S → Finset ℕ} {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
  {J ell : ℕ} {M : G → ℕ} (shared : ∀ g, Finset (Fin (M g))) (B : ℕ)
  (Δ D : PhysicalSharedLists Ps J → SharedActiveLabels P shared → G → ℤ)
  (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
  (kbig : SharedActiveLabels P shared → ℤ) (Vs : S → ℝ) (q : ℝ)
  (aux : PhysicalAuxLabels Ps (fun _ => (∅ : Finset (Fin J))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_storage_memory_symmetric
    (F : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) → ℂ)
    (hF : ∀ s, ProductMemorySymmetric (fun x => F (s, x))) :
    ∀ s, ProductMemorySymmetric (fun x =>
      physicalSmallBigStorageAction n shared B Δ D μ ρ V kbig Vs q aux F (s, x)) := by
  rintro ⟨r, L⟩ x g σ
  unfold physicalSmallBigStorageAction
  dsimp only
  rw [physical_small_big_action_completion, physical_small_big_action_completion,
    physical_small_big_storage_prefix_eq, physical_small_big_storage_prefix_eq]
  apply congrArg
    (fun z : ℂ => ((physicalCompletionMass Vs (fun _ => (∅ : Finset (Fin J))) ell *
      physicalResidueVertexWeight L (Real.sqrt q) r : ℝ) : ℂ) * z)
  exact full_active_storage_aimeBeyond_symmetric n shared B
    (fun c (_ : Unit) => Δ (physicalSharedPrefix L) c)
    (fun c (_ : Unit) => D (physicalSharedPrefix L) c) (fun _ _ => 1) μ ρ V
    (fun c _ => physicalResidueTranslationEquiv (P := Ps)
      (kbig c * (physicalSharedProduct (physicalSharedPrefix L) : ℕ)))
    (physicalSmallBigCompletion q F (physicalSharedPrefix L))
    (fun r => physical_small_big_completion_memory_symmetric q F hF (physicalSharedPrefix L) r)
    r x g σ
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
open scoped Classical
namespace Bounty
end Bounty
end
section
open Finset Filter
open scoped Classical Topology
namespace Bounty
end Bounty
end
section
open Finset Filter
open scoped Classical Topology
namespace Bounty
end Bounty
end
section
open scoped Classical
namespace Bounty
section Parameters
variable {S G : Type*} [Fintype S] [Fintype G]
  {Ps : S → Finset ℕ} {P : G → Finset ℕ} {J ell : ℕ}
  (C : G → Finset (Fin J))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedSharedD (d : PhysicalSharedLists Ps J)
    (c : SharedActiveLabels (fun g => ↥(P g))
      (fun g => physicalFullSharedIndices (ell := ell) (C g)))
    (aux : PhysicalAuxLabels P C) : ℕ :=
  physicalSharedProduct d * physicalFullSharedD C c aux
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedEdgeD (d : PhysicalSharedLists Ps J)
    (c : SharedActiveLabels (fun g => ↥(P g))
      (fun g => physicalFullSharedIndices (ell := ell) (C g)))
    (aux : PhysicalAuxLabels P C) (_g : G) : ℤ := physicalMixedSharedD C d c aux
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedEdgeDelta (k : ℤ) (d : PhysicalSharedLists Ps J)
    (c : SharedActiveLabels (fun g => ↥(P g))
      (fun g => physicalFullSharedIndices (ell := ell) (C g)))
    (aux : PhysicalAuxLabels P C) (g : G) : ℤ := -k * physicalMixedEdgeD C d c aux g
end Parameters
section BigStep
variable {G : Type*} [Fintype G] {P : G → Finset ℕ} {J ell : ℕ}
  (C : G → Finset (Fin J))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedBigStep (k : ℤ)
    (c : SharedActiveLabels (fun g => ↥(P g))
      (fun g => physicalFullSharedIndices (ell := ell) (C g)))
    (aux : PhysicalAuxLabels P C) : ℤ := k * (physicalFullSharedD C c aux : ℕ)
end BigStep
section Encoded
variable {S G : Type*} [Fintype S] [Fintype G]
  {Ps : S → Finset ℕ} {P : G → Finset ℕ} {Z : G → Type*} {J ell B : ℕ}
  (C : G → Finset (Fin J)) (d : PhysicalSharedLists Ps J)
  (L : PhysicalMarkLists P J ell) (q : ∀ g, BoundedOrderedTuple (Z g) B)
  (aux : PhysicalAuxLabels P C)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_shared_D_at_state :
    physicalMixedSharedD C d
      (productActiveMemorySplit (fun g => physicalFullSharedIndices (C g)) B
        (physicalFullMemoryState C L q)).1 aux =
      physicalSharedProduct d * physicalD C L aux := by
  rw [physicalMixedSharedD, physical_full_shared_D_eq]
end Encoded
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_active_aimeBeyond_positive_symmetric
    {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Type*} [∀ g, Fintype (P g)]
    (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
    {M : G → ℕ} (shared : ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : SharedActiveLabels P shared → Type*) [∀ c, Fintype (A c)]
    (Δ D : ∀ c, A c → G → ℤ) (ω : ∀ c, A c → ℝ)
    (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
    {R : Type*} (τ : ∀ c, A c → R ≃ R)
    (F : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B → R → ℂ)
    (hF : ∀ r, ProductMemorySymmetric (fun x => F x r)) :
    ∀ r, ProductMemorySymmetric (fun x =>
      fullActiveExternalPositiveAction n shared B A Δ D ω μ ρ V τ F x r) := by
  apply full_active_aimeBeyond_fiber_average_symmetric shared B ω _ τ _ F hF
  intro c a f hf
  rw [unrestricted_coupled_positive_cutoff_eq_product]
  exact unrestricted_positive_cutoff_product_symmetric n (Δ c a) (D c a) μ ρ V
    (fun g => (shared g)ᶜ.card) B univ f hf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_full_positive_memory_symmetric
    {S G : Type*} [Fintype S] [DecidableEq S] [Fintype G] [DecidableEq G]
    {Ps : S → Finset ℕ} {P : G → Type*} [∀ g, Fintype (P g)]
    (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
    {J ell : ℕ} {M : G → ℕ} (shared : ∀ g, Finset (Fin (M g))) (B : ℕ)
    (Δ D : PhysicalSharedLists Ps J → SharedActiveLabels P shared → G → ℤ)
    (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
    (kbig : SharedActiveLabels P shared → ℤ) (Vs : S → ℝ) (q : ℝ)
    (F : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) → ℂ)
    (hF : ∀ s, ProductMemorySymmetric (fun x => F (s, x))) :
    ∀ s, ProductMemorySymmetric (fun x =>
      physicalSmallBigFullPhasedAction n shared B Δ D μ ρ V kbig Vs q (fun _ _ => 1) F (s, x)) := by
  let aux : PhysicalAuxLabels Ps (fun _ => (∅ : Finset (Fin J))) :=
    fun _ j => False.elim (notMem_empty j.val j.property)
  rw [← physical_small_big_full_positive_eq n shared B Δ D μ ρ V kbig Vs q aux F]
  rintro ⟨r, L⟩ x g σ
  dsimp only
  rw [physical_small_big_action_completion, physical_small_big_action_completion,
    physical_small_big_full_prefix_eq, physical_small_big_full_prefix_eq,
    ← full_active_aimeBeyond_positive_eq_sum, ← full_active_aimeBeyond_positive_eq_sum]
  apply congrArg
    (fun z : ℂ => ((physicalCompletionMass Vs (fun _ => (∅ : Finset (Fin J))) ell *
      physicalResidueVertexWeight L (Real.sqrt q) r : ℝ) : ℂ) * z)
  exact full_active_aimeBeyond_positive_symmetric n shared B (fun _ => Unit)
    (fun c _ => Δ (physicalSharedPrefix L) c) (fun c _ => D (physicalSharedPrefix L) c)
    (fun _ _ => 1) μ ρ V
    (fun c _ => physicalResidueTranslationEquiv (P := Ps)
      (kbig c * (physicalSharedProduct (physicalSharedPrefix L) : ℕ)))
    (physicalSmallBigCompletion q F (physicalSharedPrefix L))
    (fun r => physical_small_big_completion_memory_symmetric q F hF (physicalSharedPrefix L) r)
    r x g σ
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_off_determinant_bound {E N M H : Finset ℕ} {Elo U : ℝ}
    (hElo : 0 < Elo) (hE : ∀ e ∈ E, Elo ≤ (e : ℝ))
    (hM : ∀ m ∈ M, (m : ℝ) ≤ U) {x : TypeIIOffIndex}
    (hx : x ∈ typeIIOffDiagonalSupport E N M H) :
    |((typeIIShiftMap x).1.1 : ℝ)| ≤ U / (2 * Elo) := by
  obtain ⟨he, hn, hm, hh, hm', hh', hne, hfirst, hsecond⟩ := mem_typeII_off_diagonal_support.mp hx
  obtain ⟨k, hk, _⟩ := typeII_determinant_unique_nat hfirst hsecond hne
  have hdiff : |(x.2.2.1 : ℝ) - x.2.1.1| ≤ U := by
    apply abs_le.mpr
    constructor
    · linarith [hM _ hm, Nat.cast_nonneg (α := ℝ) x.2.2.1]
    · linarith [hM _ hm', Nat.cast_nonneg (α := ℝ) x.2.1.1]
  have hb := typeII_determinant_abs_le_of_difference hElo (hE _ he) hdiff hk.2.1
  simpa only [typeIIShiftMap, hk.2.2.2] using hb
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_determinant_interval_coverage {E N M H : Finset ℕ} {Elo U : ℝ} {B : ℕ}
    (hElo : 0 < Elo) (hE : ∀ e ∈ E, Elo ≤ (e : ℝ))
    (hM : ∀ m ∈ M, (m : ℝ) ≤ U) (hB : U / (2 * Elo) ≤ B)
    {x : TypeIIOffIndex} (hx : x ∈ typeIIOffDiagonalSupport E N M H) :
    (typeIIShiftMap x).1.1 ∈ Icc (-(B : ℤ)) (B : ℤ) := by
  have hr := (typeII_off_determinant_bound hElo hE hM hx).trans hB
  have hi : |(typeIIShiftMap x).1.1| ≤ (B : ℤ) := by exact_mod_cast hr
  exact mem_Icc.mpr (abs_le.mp hi)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_cross_product_interval_coverage {E N M H : Finset ℕ} {x : TypeIIOffIndex}
    (hx : x ∈ typeIIOffDiagonalSupport E N M H) :
    (typeIIShiftMap x).1.2 ∈ Icc 0 (M.sup id * H.sup id) := by
  obtain ⟨he, hn, hm, hh, hm', hh', hne, hfirst, hsecond⟩ := mem_typeII_off_diagonal_support.mp hx
  apply mem_Icc.mpr
  exact ⟨Nat.zero_le _, Nat.mul_le_mul (le_sup (f := id) hm') (le_sup (f := id) hh)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_off_diagonal_energy_eq_bounded_determinant_sum
    (E N M H : Finset ℕ) (η : ℕ → ℕ → ℝ) (α aH : ℕ → ℂ)
    {Elo U W : ℝ} {B : ℕ}
    (hElo : 0 < Elo) (hE : ∀ e ∈ E, Elo ≤ (e : ℝ))
    (hM : ∀ m ∈ M, (m : ℝ) ≤ U) (hB : U / (2 * Elo) ≤ B) (hBW : (B : ℝ) ≤ W)
    (hrough : ∀ m ∈ M, ∀ p ∈ m.primeFactors, W < (p : ℝ)) :
    typeIIOffDiagonalEnergy E N M H η α aH =
      ∑ y ∈ typeIIDeterminantDomain E N M H (Icc (-(B : ℤ)) B) (Icc 0 (M.sup id * H.sup id)),
        typeIIShiftWeight η α aH y := by
  apply typeII_off_diagonal_energy_eq_determinant_sum E N M H _ _ η α aH hrough
  · intro k hk
    have hi : |k| ≤ (B : ℤ) := abs_le.mpr (mem_Icc.mp hk)
    have hr : |(k : ℝ)| ≤ (B : ℝ) := by exact_mod_cast hi
    exact hr.trans hBW
  · intro x hx
    exact typeII_determinant_interval_coverage hElo hE hM hB hx
  · intro x hx
    exact typeII_cross_product_interval_coverage hx
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_path_positive_edge_eq
    {H K S G : Type} [Fintype S] [Fintype G] [dG : DecidableEq G]
    {Ps : S → Finset ℕ} {P : G → Type} [∀ g, Fintype (P g)]
    (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)] {J ell : ℕ} {M : G → ℕ}
    (shared : K → ∀ g, Finset (Fin (M g))) (B : ℕ) (A : K → Type) [∀ k, Fintype (A k)]
    (Δ D : ∀ k, PhysicalSharedLists Ps J → SharedActiveLabels P (shared k) → A k → G → ℤ)
    (kbig : ∀ k, SharedActiveLabels P (shared k) → A k → ℤ)
    (ω : ∀ k, A k → ℝ) (μ : ∀ g, P g → ℝ)
    (qghost : H → ℝ) (ρ : ℝ) (Vedge Vghost : G → ℝ) (Vs : S → ℝ) (qsmall : ℝ)
    (hVs : ∀ s, 0 < Vs s) (hω : ∀ k a, 0 ≤ ω k a)
    (hμ : ∀ g p, 0 ≤ μ g p) (hρ : 0 ≤ ρ) (hV : ∀ g, 0 ≤ Vedge g)
    (k : K)
    (F : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) → ℂ) :
    physicalSmallBigPathPositiveAction n shared B A Δ D kbig ω μ qghost ρ
      Vedge Vghost Vs qsmall (some (.inr k)) F =
      fun s => ∑ a : A k, (ω k a : ℂ) *
        physicalSmallBigFullPhasedAction n (shared k) B
          (fun d c => Δ k d c a) (fun d c => D k d c a) μ ρ Vedge
          (fun c => kbig k c a) Vs qsmall (fun _ _ => 1) F s := by
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  funext s
  unfold physicalSmallBigPathPositiveAction finiteLocalEventAction
  dsimp only [physicalSmallBigPathEventFintype, PhysicalSmallBigPathEvent]
  rw [Fintype.sum_prod_type]
  simp only [Fintype.sum_sigma]
  rw [sum_comm]
  simp only [physicalSmallBigFullPhasedAction, physicalSmallBigPhasedAction,
    Fintype.sum_prod_type, Fintype.sum_sigma, Fintype.sum_unique, mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro L _
  apply sum_congr rfl
  intro e _
  have hw := physical_small_big_path_edge_weight_nonneg n shared B A Δ D kbig ω μ qghost ρ
    Vedge Vs qsmall hVs hω hμ hρ hV k s (L, ⟨a, e⟩)
  simp only [physicalSmallBigPathPositiveWeight, abs_of_nonneg hw]
  unfold physicalSmallBigPathEventWeight physicalSmallBigPathEventTarget
    physicalSmallBigPositiveWeight physicalSmallBigFullWeight physicalSmallBigTarget
    physicalSmallBigFullTarget fullActiveEdgeEventWeight fullActiveEdgeEventTarget
  dsimp only
  split_ifs <;> push_cast <;> ring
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
variable {H K S G : Type} [Fintype S] [Fintype G]
  {Ps : S → Finset ℕ} {P : G → Type}
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : G → ℕ}
  (shared : K → ∀ g, Finset (Fin (M g))) (B : ℕ) (A : K → Type)
  (Δ D : ∀ k, PhysicalSharedLists Ps J → SharedActiveLabels P (shared k) → A k → G → ℤ)
  (kbig : ∀ k, SharedActiveLabels P (shared k) → A k → ℤ)
  (ω : ∀ k, A k → ℝ) (μ : ∀ g, P g → ℝ)
  (qghost : H → ℝ) (ρ : ℝ) (Vedge Vghost : G → ℝ) (Vs : S → ℝ) (qsmall : ℝ)
variable [∀ g, Fintype (P g)] [∀ g p, NeZero (n g p)] [∀ k, Fintype (A k)]
end
end Bounty
end
section
open Finset Classical
namespace Bounty
section
variable {H K S G : Type} {Ps : S → Finset ℕ} {P : G → Type}
  [Fintype S] [Fintype G]
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : G → ℕ}
  (shared : K → ∀ g, Finset (Fin (M g))) (B : ℕ) (A : K → Type)
  (Δ D : ∀ k, PhysicalSharedLists Ps J → SharedActiveLabels P (shared k) → A k → G → ℤ)
  (kbig : ∀ k, SharedActiveLabels P (shared k) → A k → ℤ)
end
end Bounty
end
section
open Finset Classical
namespace Bounty
section
variable {H K S G : Type} {Ps : S → Finset ℕ} {P : G → Type}
  [Fintype S] [Fintype G]
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : G → ℕ}
  (shared : K → ∀ g, Finset (Fin (M g))) (A : K → Type)
  (Δ D : ∀ k, PhysicalSharedLists Ps J → SharedActiveLabels P (shared k) → A k → G → ℤ)
  {b B : ℕ} (h : b ≤ B)
  (kbig : ∀ k, SharedActiveLabels P (shared k) → A k → ℤ)
  (ω : ∀ k, A k → ℝ) (μ : ∀ g, P g → ℝ)
  (qghost : H → ℝ) (ρ : ℝ) (V : G → ℝ) (Vs : S → ℝ) (qsmall : ℝ)
variable [∀ g, Fintype (P g)] [∀ g p, NeZero (n g p)] [∀ k, Fintype (A k)]
end
end Bounty
end
section
open Finset Classical
namespace Bounty
section
variable {H K S G : Type} {Ps : S → Finset ℕ} {P : G → Type}
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : G → ℕ}
  (shared : K → ∀ g, Finset (Fin (M g))) (A : K → Type)
  (Δ D : ∀ k, PhysicalSharedLists Ps J → SharedActiveLabels P (shared k) → A k → G → ℤ)
variable [Fintype S] [Fintype G]
  (kbig : ∀ k, SharedActiveLabels P (shared k) → A k → ℤ)
end
section
variable {S G : Type*} [Fintype S] [Fintype G]
  {Ps : S → Finset ℕ} {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
  {J ell : ℕ} {M : G → ℕ} (shared : ∀ g, Finset (Fin (M g)))
  (Δ D : PhysicalSharedLists Ps J → SharedActiveLabels P shared → G → ℤ)
  (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
  (kbig : SharedActiveLabels P shared → ℤ)
end
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIIRealE (y : TypeIIShiftIndex) : ℝ :=
  ((y.2.2.1 : ℝ) - y.2.1.1) / (2 * (y.1.1 : ℝ))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIIRealN (y : TypeIIShiftIndex) : ℝ :=
  ((y.2.2.1 : ℝ) - y.2.1.1) * y.1.2 /
    ((y.1.1 : ℝ) * y.2.1.1 * y.2.2.1) + 1 / (y.2.1.1 : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_real_coordinate_algebra {m m' e n h z k : ℝ}
    (hm : m ≠ 0) (hm' : m' ≠ 0) (hk : k ≠ 0)
    (hdet : m' - m = 2 * e * k) (heq : m * n = 2 * e * h + 1)
    (hz : z = m' * h) :
    e = (m' - m) / (2 * k) ∧ n = (m' - m) * z / (k * m * m') + 1 / m := by
  constructor
  · apply (eq_div_iff (mul_ne_zero (by norm_num) hk)).mpr
    linear_combination -hdet
  · rw [hdet, hz]
    field_simp
    linear_combination heq
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_normalized_e_log_coordinates (U E k t₁ t₂ : ℝ) :
    ((U * Real.exp t₂ - U * Real.exp t₁) / (2 * k)) / E =
      (U / (2 * k * E)) * (Real.exp t₂ - Real.exp t₁) := by
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_normalized_n_log_coordinates (U V Z k t₁ t₂ t₃ : ℝ)
    (hU : U ≠ 0) (hV : V ≠ 0) (hk : k ≠ 0) :
    (((U * Real.exp t₂ - U * Real.exp t₁) * (Z * Real.exp t₃) /
      (k * (U * Real.exp t₁) * (U * Real.exp t₂)) + 1 / (U * Real.exp t₁)) / V) =
      (Z / (k * U * V)) * (Real.exp (t₃ - t₁) - Real.exp (t₃ - t₂)) +
        (1 / (U * V)) * Real.exp (-t₁) := by
  rw [Real.exp_sub, Real.exp_sub, Real.exp_neg]
  field_simp
end Bounty
end
section
open Finset MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def activeAllocationFrequencyInput {N : ℕ}
    (active : Fin N → Bool) (s : Fin N → ℝ)
    (ξ : ActiveAllocationIndex active → ℝ) (i : Fin N) : ℝ :=
  if hi : active i = true then 2 * Real.pi * ξ ⟨i, hi⟩ / s i else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem active_allocation_frequency_sum {N : ℕ} (R : ℝ)
    (v s : Fin N → ℝ) (active take : Fin N → Bool)
    (ξ : ActiveAllocationIndex active → ℝ) :
    (∑ i, activeAllocationFrequencyInput active s ξ i *
      (orderedSlotResidual R (fun j => if take j then 1 else 0) v i - v i)) =
      2 * Real.pi * ∑ i : ActiveAllocationIndex active,
        ξ i * ((allocationPrefixResidual v R take i.val - v i.val) / s i.val) := by
  classical
  simp_rw [← allocation_prefix_eq_ordered_residual]
  calc
    _ = ∑ i ∈ univ.filter (fun i => active i = true),
        activeAllocationFrequencyInput active s ξ i *
          (allocationPrefixResidual v R take i - v i) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro i hi
      by_cases ha : active i = true
      · simp [ha]
      · simp [activeAllocationFrequencyInput, ha]
    _ = ∑ i : ActiveAllocationIndex active,
        activeAllocationFrequencyInput active s ξ i.val *
          (allocationPrefixResidual v R take i.val - v i.val) := sum_subtype _ (by simp) _
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro i hi
      simp only [activeAllocationFrequencyInput, i.property, dite_true]
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem active_allocation_integrand_phase {N : ℕ} (A R : ℝ)
    (v s : Fin N → ℝ) (active take : Fin N → Bool)
    (ξ : ActiveAllocationIndex active → ℝ) :
    activeAllocationFourierIntegrand A R v s active take ξ =
      Complex.exp (Complex.I * ((2 * Real.pi * ∑ i : ActiveAllocationIndex active,
        ξ i * ((allocationPrefixResidual v R take i.val - v i.val) / s i.val) : ℝ) : ℂ)) *
          activeAllocationFourierWeight A active take ξ := by
  simp only [activeAllocationFourierIntegrand, activeAllocationFourierWeight,
    typeIICutoffFourierIntegrand, prod_mul_distrib]
  rw [← Complex.exp_sum]
  congr 2
  simp only [mul_sum, Complex.ofReal_sum]
  apply sum_congr rfl
  intro i hi
  push_cast
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem active_allocation_prime_powers_separated {N : ℕ} (A R : ℝ)
    (p s : Fin N → ℝ) (hp : ∀ i, 0 < p i) (active take : Fin N → Bool)
    (ξ : ActiveAllocationIndex active → ℝ) :
    activeAllocationFourierIntegrand A R (fun i => Real.log (p i)) s active take ξ =
      (Complex.exp (Complex.I * ((R * ∑ i, activeAllocationFrequencyInput active s ξ i : ℝ) : ℂ)) *
        ∏ j, (p j : ℂ) ^ ((orderedSlotFrequency (fun i => if take i then 1 else 0)
          (activeAllocationFrequencyInput active s ξ) j : ℂ) * Complex.I)) *
            activeAllocationFourierWeight A active take ξ := by
  rw [active_allocation_integrand_phase, ← active_allocation_frequency_sum,
    ordered_slot_prime_power_separation R _ p _ hp]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem active_allocation_inactive_frequency_zero {N : ℕ}
    (active take : Fin N → Bool) (s : Fin N → ℝ)
    (ξ : ActiveAllocationIndex active → ℝ) (i : Fin N)
    (ha : active i = false) (ht : take i = false) :
    orderedSlotFrequency (fun j => if take j then 1 else 0)
      (activeAllocationFrequencyInput active s ξ) i = 0 := by
  simp [orderedSlotFrequency, activeAllocationFrequencyInput, ha, ht]
end Bounty
end
section
open Finset MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def activeAllocationBoxMeasure {N : ℕ} (active : Fin N → Bool)
    (R : ℝ) : Measure (ActiveAllocationIndex active → ℝ) :=
  Measure.pi (fun _ : ActiveAllocationIndex active => volume.restrict {ξ : ℝ | ‖ξ‖ ≤ R})
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem active_allocation_box_integrable {N : ℕ} (A E R : ℝ)
    (v s : Fin N → ℝ) (active take : Fin N → Bool) :
    Integrable (activeAllocationFourierIntegrand A E v s active take)
      (activeAllocationBoxMeasure active R) :=
  Integrable.fintype_prod (fun i =>
    (typeII_cutoff_fourier_integrand_integrable A _ (take i.val)).integrableOn)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem active_allocation_box_factorization {N : ℕ} (A E R : ℝ)
    (v s : Fin N → ℝ) (active take : Fin N → Bool) :
    (∫ ξ : ActiveAllocationIndex active → ℝ,
      activeAllocationFourierIntegrand A E v s active take ξ
        ∂activeAllocationBoxMeasure active R) =
      ∏ i : ActiveAllocationIndex active, ∫ ξ in {ξ : ℝ | ‖ξ‖ ≤ R},
        typeIICutoffFourierIntegrand A (take i.val)
          ((allocationPrefixResidual v E take i.val - v i.val) / s i.val) ξ :=
  integral_fintype_prod_eq_prod _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem active_allocation_truncation_le {N : ℕ} (A C D E : ℝ) (M : ℕ)
    (hC1 : 1 ≤ C)
    (hC : ∀ take : Bool, (∫ ξ : ℝ, ‖typeIICutoffFourier A take ξ‖) ≤ C)
    (hD : 0 ≤ D)
    (hdecay : ∀ take : Bool, ∀ R : ℝ, 1 ≤ R → ∀ t : ℝ,
      ‖(typeIISmoothCutoff A take t : ℂ) -
        ∫ ξ in {ξ : ℝ | ‖ξ‖ ≤ R}, typeIICutoffFourierIntegrand A take t ξ‖ ≤
          D * R ^ (-(M : ℝ)))
    (v s : Fin N → ℝ) (active take : Fin N → Bool)
    (hkeep : ∀ i, active i = false → take i = false) {R : ℝ} (hR : 1 ≤ R) :
    ‖(compactAllocationWeight A N v s active E take : ℂ) -
      ∫ ξ : ActiveAllocationIndex active → ℝ,
        activeAllocationFourierIntegrand A E v s active take ξ
          ∂activeAllocationBoxMeasure active R‖ ≤
      N * D * C ^ (N - 1) * R ^ (-(M : ℝ)) := by
  rw [compact_allocation_active_product A E v s active take hkeep,
    Complex.ofReal_prod, active_allocation_box_factorization]
  have hC0 : 0 ≤ C := by linarith
  have hR0 : 0 ≤ R := by linarith
  have hbound := complex_finset_product_error
    (univ : Finset (ActiveAllocationIndex active))
    (fun i => (typeIISmoothCutoff A (take i.val)
      ((allocationPrefixResidual v E take i.val - v i.val) / s i.val) : ℂ))
    (fun i => ∫ ξ in {ξ : ℝ | ‖ξ‖ ≤ R}, typeIICutoffFourierIntegrand A (take i.val)
      ((allocationPrefixResidual v E take i.val - v i.val) / s i.val) ξ)
    hC0 (mul_nonneg hD (Real.rpow_nonneg hR0 _))
    (fun i _ => by
      have hb := typeII_smooth_cutoff_bounds A
        ((allocationPrefixResidual v E take i.val - v i.val) / s i.val) (take i.val)
      simpa only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hb.1] using hb.2.trans hC1)
    (fun i _ => typeII_cutoff_fourier_truncated_norm_le A C R _ (take i.val) (hC _))
    (fun i _ => hdecay (take i.val) R hR _)
  have hcard : Fintype.card (ActiveAllocationIndex active) ≤ N := by
    simpa only [Fintype.card_fin] using Fintype.card_subtype_le (fun i => active i = true)
  simp only [card_univ] at hbound
  apply hbound.trans
  calc
    _ ≤ (N : ℝ) * (D * R ^ (-(M : ℝ))) * C ^ (N - 1) := by
      apply mul_le_mul
      · exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hcard)
          (mul_nonneg hD (Real.rpow_nonneg hR0 _))
      · exact pow_le_pow_right₀ hC1 (Nat.sub_le_sub_right hcard 1)
      · positivity
      · positivity
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem active_allocation_fourier_bounds (A : ℝ) :
    ∃ C : ℝ, 1 ≤ C ∧
      (∀ (N : ℕ) (active take : Fin N → Bool),
        (∫ ξ : ActiveAllocationIndex active → ℝ,
          ‖activeAllocationFourierWeight A active take ξ‖) ≤ C ^ N) ∧
      ∀ M : ℕ, ∃ D : ℝ, 0 < D ∧
        ∀ (N : ℕ) (E : ℝ) (v s : Fin N → ℝ) (active take : Fin N → Bool),
          (∀ i, active i = false → take i = false) → ∀ R : ℝ, 1 ≤ R →
            ‖(compactAllocationWeight A N v s active E take : ℂ) -
              ∫ ξ : ActiveAllocationIndex active → ℝ,
                activeAllocationFourierIntegrand A E v s active take ξ
                  ∂activeAllocationBoxMeasure active R‖ ≤
              N * D * C ^ (N - 1) * R ^ (-(M : ℝ)) := by
  obtain ⟨C, hC1, hC⟩ := typeII_cutoff_fourier_l1_bound A
  refine ⟨C, hC1, fun N active take => active_allocation_fourier_l1_le A C hC1 hC active take, ?_⟩
  intro M
  obtain ⟨D, hD, hdecay⟩ := typeII_cutoff_fourier_rapid_truncation A M
  exact ⟨D, hD, fun N E v s active take hkeep R hR =>
    active_allocation_truncation_le A C D E M hC1 hC hD.le hdecay v s active take hkeep hR⟩
end Bounty
end
section
open Finset Filter Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_rough_slot_scale {c b : ℝ} (hb : 0 < b) :
    ∃ J : ℕ, ∀ j : ℕ, J < j → (6/5 : ℝ)*c/2^j ≤ b/4 := by
  have hpow : ∀ᶠ j : ℕ in atTop, 24*c/(5*b) ≤ (2 : ℝ)^j :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ)<2)).eventually
      (eventually_ge_atTop (24*c/(5*b)))
  obtain ⟨J,hJ⟩ := eventually_atTop.mp hpow
  refine ⟨J, fun j hj => ?_⟩
  have hh := (div_le_iff₀ (by positivity : (0 : ℝ)<5*b)).mp (hJ j hj.le)
  apply (div_le_iff₀ (by positivity : (0 : ℝ)<2^j)).mpr
  nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_compact_range_exact {c b : ℝ} (hc : 0 < c) (hb : 0 < b)
    {r : ℕ} (hr : 6 ≤ r) (jStar : ℕ)
    (hscale : (6/5 : ℝ)*c/2^jStar ≤ b/4) :
    ∀ᶠ L : ℝ in atTop, ∀ (E q : ℝ), 1 ≤ E → log E ≤ (1-b)*L →
      ∀ u ∈ arithmeticProductWindow 1 (exp L),
      (primePoolPart ((candidatePIndices c L).biUnion (candidatePBand (c*L))) u : ℝ) ≤ exp (b/4*L) →
      candidateCompactRangeCoefficient c L q r jStar E u = candidateCoefficient c L q r jStar u := by
  filter_upwards [eventually_candidate_good_tuple_compact_allocation hc hr,
    eventually_fixed_candidateQ_prefix hc jStar, eventually_gt_atTop (1 : ℝ)]
    with L hgood hjPrefix hL
  intro E q hE hlogE u hu hP
  have hL0 : 0 < L := zero_lt_one.trans hL
  have hj : jStar ∈ candidateQIndices c L := hjPrefix (mem_Icc.mpr ⟨Nat.zero_le _, le_rfl⟩)
  let P := primePoolPart ((candidatePIndices c L).biUnion (candidatePBand (c*L))) u
  have hsum : candidateCompactRangeQWeight c L r jStar E
      (primePoolFreePart ((candidatePIndices c L).biUnion (candidatePBand (c*L))) u) =
      candidateQWeight c L r jStar
        (primePoolFreePart ((candidatePIndices c L).biUnion (candidatePBand (c*L))) u) := by
    unfold candidateCompactRangeQWeight candidateQWeight orderedSlotWeight
    refine sum_congr ?_ ?_
    · ext x; simp only [mem_univ]
    intro x hx
    split_ifs with hxprod
    · have hprod : P*orderedSlotProduct (candidateQSlotChoices c L r jStar) x = u := by
        rw [hxprod]
        exact primePoolPart_mul_primePoolFreePart _ _
      have htotal : exp L ≤ (P*orderedSlotProduct (candidateQSlotChoices c L r jStar) x : ℕ) := by
        rw [hprod]
        have hh : exp L < (u : ℝ) := by simpa only [one_mul] using
          ((mem_arithmeticProductWindow_iff one_ne_zero (exp L)).mp hu).1
        exact hh.le
      have hxlog := (candidate_Q_slot_log_bounds c L r jStar
        (candidateRoughSlot c L r jStar (by omega) hj) (x _).property).2
      simp only [candidateRoughSlot] at hxlog
      have hxpos : (0 : ℝ) < (x (candidateRoughSlot c L r jStar (by omega) hj)).val := by
        exact_mod_cast Nat.pos_of_ne_zero (candidate_Q_slot_nonzero c L r jStar _ (x _).property)
      have hxsmall : ((x (candidateRoughSlot c L r jStar (by omega) hj)).val : ℝ) ≤ exp (b/4*L) := by
        apply (log_le_iff_le_exp hxpos).mp
        apply hxlog.trans
        convert mul_le_mul_of_nonneg_right hscale hL0.le using 1 <;> ring
      have hretained : (P*(x (candidateRoughSlot c L r jStar (by omega) hj)).val : ℕ) ≤ exp (b/2*L) := by
        calc
          _ = (P : ℝ)*((x (candidateRoughSlot c L r jStar (by omega) hj)).val : ℝ) := by norm_cast
          _ ≤ exp (b/4*L)*exp (b/4*L) := mul_le_mul hP hxsmall (Nat.cast_nonneg _) (exp_pos _).le
          _ = _ := by rw [← exp_add]; congr 1; ring
      have hunit := (hgood jStar P hj x E b hb.le hE htotal hretained hlogE).2
      rw [candidate_range_allocation_mass_eq_one c L r jStar x E hunit]
      intro take ht
      exact candidate_allocation_good_tuple_range hc hL0 (log_pos hL) hb.le hE hr hj x
        htotal hretained hlogE take (lt_of_lt_of_le ht
          (candidate_compact_allocation_bounds c L r jStar x (log E) take).2)
    · rfl
  unfold candidateCompactRangeCoefficient candidateCoefficient
  rw [hsum]
end Bounty
end
section
open Finset Classical
namespace Bounty
section Full
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*}
  (n : (g : Fin N) → P g → ℕ) {M : Fin N → ℕ}
  (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*)
  (Δ D : ∀ k c, A k c → Fin N → ℤ) (steps : List (Option (J ⊕ K)))
  (residual : ∀ (tag : Option (J ⊕ K)) s, FullPermutationMixedEvent n S B A Δ D tag s → ℂ)
  (initial : (g : Fin N) → Finset (P g))
  (code : BirthForestCode (Fintype.card (FullMixedBirthAddress S B steps)))
  (θ : (Fin (Fintype.card (FullMixedBirthAddress S B steps)) ×
    Fin (Fintype.card (FullMixedBirthAddress S B steps))) → ℝ)
  (encode : ((g : Fin N) × P g) → ℤ)
end Full
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordered_slot_complex_error_bound {I : Type*} [Fintype I] [DecidableEq I]
    (choices : I → Finset ℕ) {Z : ℝ} (hZ : 0 < Z) (n : ℕ)
    (f g : (∀ i, choices i) → ℂ) {err : ℝ}
    (hfg : ∀ x, ‖f x-g x‖ ≤ err) :
    ‖(∑ x : ∀ i, choices i, if orderedSlotProduct choices x=n then f x/(Z : ℂ) else 0) -
        ∑ x : ∀ i, choices i, if orderedSlotProduct choices x=n then g x/(Z : ℂ) else 0‖ ≤
      err*orderedSlotWeight choices Z n := by
  classical
  have sum_compare (s t : Finset (∀ i, choices i)) (a b : (∀ i, choices i) → ℝ)
      (hst : s=t) (hab : ∀ x ∈ s, a x ≤ b x) : (∑ x ∈ s, a x) ≤ ∑ x ∈ t, b x := by
    rw [← hst]
    exact sum_le_sum hab
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  unfold orderedSlotWeight
  rw [mul_sum]
  apply sum_compare
  · ext x; simp only [mem_univ]
  intro x hx
  by_cases h : orderedSlotProduct choices x=n
  · simp only [h, if_true, ← sub_div, norm_div, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos hZ]
    simpa only [mul_one_div] using div_le_div_of_nonneg_right (hfg x) hZ.le
  · simp only [h, if_false, sub_self, norm_zero, mul_zero, le_refl]
end Bounty
end
section
open Finset Filter MeasureTheory Real
namespace Bounty
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_reciprocal_square_sum_le (P : Finset ℕ) {M : ℝ}
    (hM : 0 < M) (hP : ∀ p ∈ P, M ≤ (p : ℝ)) :
    (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ≤ (1 / M) * ∑ p ∈ P, 1 / (p : ℝ) := by
  rw [mul_sum]
  apply sum_le_sum
  intro p hp
  calc
    1 / (p : ℝ) ^ 2 = (1 / (p : ℝ)) * (1 / (p : ℝ)) := by ring
    _ ≤ (1 / M) * (1 / (p : ℝ)) :=
      mul_le_mul_of_nonneg_right (one_div_le_one_div_of_le hM (hP p hp)) (by positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_weighted_reciprocal_squares_le {a : ℝ}
    (ha : 0 < a) (C D : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (P : Finset ℕ) (H : ℝ), 0 ≤ H →
      H * (∑ p ∈ P, 1 / (p : ℝ)) ≤ L ^ C →
      (∀ p ∈ P, Real.exp (L ^ a) ≤ (p : ℝ)) →
      H * (∑ p ∈ P, 1 / (p : ℝ) ^ 2) ≤ L ^ (-D) := by
  filter_upwards [eventually_rpow_mul_exp_neg_rpow_le ha C D] with L hL
  intro P H hH hmass hP
  calc
    _ ≤ H * ((1 / Real.exp (L ^ a)) * ∑ p ∈ P, 1 / (p : ℝ)) :=
      mul_le_mul_of_nonneg_left (finite_reciprocal_square_sum_le P (Real.exp_pos _) hP) hH
    _ = (H * (∑ p ∈ P, 1 / (p : ℝ))) * Real.exp (-(L ^ a)) := by
      rw [Real.exp_neg]; ring
    _ ≤ L ^ C * Real.exp (-(L ^ a)) :=
      mul_le_mul_of_nonneg_right hmass (Real.exp_pos _).le
    _ ≤ _ := hL
end Bounty
end
section
open MeasureTheory
namespace Bounty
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
noncomputable def fullMixedCommonPathHistory
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (p : FullPermutationMixedPath n S B A Δ D steps s)
    (history : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P))
    (t : ℕ) (i : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps))) : Option (Sigma P) :=
  if (fullMixedCommonIndexStage M B steps i).val ≤ t then
    fullMixedCommonBirthLabel n S B A Δ D steps s p (fullMixedCommonBirthOrder M B steps i)
  else history i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_path_history_zero
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (p : FullPermutationMixedPath n S B A Δ D steps s)
    (history : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P)) :
    fullMixedCommonPathHistory n S B A Δ D steps s p history 0 =
      fullMixedCommonHistorySeed n B steps s history := by
  funext i
  obtain ⟨a, rfl⟩ := (fullMixedCommonBirthOrder M B steps).symm.surjective i
  cases a <;>
    simp [fullMixedCommonPathHistory, fullMixedCommonHistorySeed, fullMixedCommonIndexStage,
      full_mixed_common_initial_label]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_path_history_write
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (p : FullPermutationMixedPath n S B A Δ D steps s)
    (history : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P))
    (u : Fin steps.length) :
    fullMixedCommonHistoryWrite n S B A Δ D steps u
      (fullMixedOwnerOccurrence n S B A Δ D steps s p u).1
      (fullMixedOwnerOccurrence n S B A Δ D steps s p u).2
      (fullMixedCommonPathHistory n S B A Δ D steps s p history u.val) =
      fullMixedCommonPathHistory n S B A Δ D steps s p history (u.val + 1) := by
  funext i
  obtain ⟨a, rfl⟩ := (fullMixedCommonBirthOrder M B steps).symm.surjective i
  cases a with
  | inl a =>
    simp [fullMixedCommonHistoryWrite, fullMixedCommonAddressWrite,
      fullMixedCommonPathHistory, fullMixedCommonIndexStage]
  | inr a =>
    rcases a with ⟨v, a⟩
    by_cases hv : v = u
    · subst v
      rw [full_mixed_common_history_write_here]
      simp only [fullMixedCommonPathHistory, fullMixedCommonIndexStage,
        Equiv.apply_symm_apply, Fin.val_succ, le_refl, if_true, full_mixed_common_new_label]
      exact (full_mixed_common_path_label_occurrence n S B A Δ D steps s p u a).symm
    · rw [full_mixed_common_history_write_other n S B A Δ D steps u _ _ _ _ (by
        simpa only [Equiv.apply_symm_apply, fullMixedCommonOwner, ne_eq, Option.some.injEq] using hv)]
      simp only [fullMixedCommonPathHistory, fullMixedCommonIndexStage, Equiv.apply_symm_apply, Fin.val_succ]
      have hval : v.val ≠ u.val := fun h => hv (Fin.ext h)
      by_cases h : v.val + 1 ≤ u.val
      · have h' : v.val + 1 ≤ u.val + 1 := by omega
        simp only [if_pos h, if_pos h']
      · have h' : ¬v.val + 1 ≤ u.val + 1 := by omega
        simp only [if_neg h, if_neg h']
end History
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem logarithmic_low_frequency_kernel (a b : ℕ) (U t : ℝ)
    (hU : 1 ≤ U) (ha : U ≤ (a : ℝ)) (hab : a ≤ b) (hb : (b : ℝ) ≤ 2*U)
    (htmax : |t| ≤ U) :
    ‖∑ n ∈ Icc a b, Complex.exp ((t*Real.log (n : ℝ) : ℝ)*Complex.I)‖ ≤
      24*Real.pi*U/(1+|t|) := by
  have hUp : 0 < U := lt_of_lt_of_le (by norm_num) hU
  have hden : 0 < 1+|t| := by positivity
  by_cases hsmall : |t| ≤ 1
  · exact (norm_nat_log_phase_small a b U t hU ha hb hsmall).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (by nlinarith [Real.pi_gt_three] : (4 : ℝ) ≤ 24*Real.pi)
          hUp.le) hden.le)
  · have ht1 : 1 < |t| := lt_of_not_ge hsmall
    have htp : 0 < |t| := lt_trans (by norm_num) ht1
    have htne : t ≠ 0 := abs_pos.mp htp
    calc
      _ ≤ 12*Real.pi*U/|t| := nat_logarithmic_first_derivative a b U t hU ha hab hb htne htmax
      _ ≤ 24*Real.pi*U/(1+|t|) := by
        apply (div_le_div_iff₀ htp hden).mpr
        have hh := mul_le_mul_of_nonneg_left (show 1+|t| ≤ 2*|t| by linarith)
          (show 0 ≤ 12*Real.pi*U by positivity)
        nlinarith
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_affine_logarithmic_derivative_band_bound (k : ℕ) (C : ℝ)
    (hk : 2 ≤ k) (hC : 1 ≤ C) :
    ∃ D : ℝ, 0 < D ∧ ∀ (N ε q c u : ℝ) (a b : ℤ),
      1 ≤ N → 0 ≤ ε → ε ≤ 1 → (k : ℝ)^2 ≤ N →
      2 ≤ N^(ε/(2*(k : ℝ))) → 0 < q →
      N^((k : ℝ)-2+ε) ≤ |u| → |u| ≤ N^((k : ℝ)-ε) →
      N ≤ (a : ℝ)+c/q → (b : ℝ)+1+c/q ≤ C*N →
      ‖∑ n ∈ Icc a b, Complex.exp (((u*Real.log (q*(n : ℝ)+c) : ℝ) : ℂ)*Complex.I)‖ ≤
        D*N*N^(-(ε/((k : ℝ)*(2:ℝ)^(k-1)))) := by
  obtain ⟨T0,hT0,hterm⟩ := exists_mixed_terminal_power_saving k (C+5) hk (by linarith)
  let R := max 4 T0
  have hR : 4 ≤ R := le_max_left _ _
  have hRp : 0 < R := by linarith
  have hCp : 0 < C := by linarith
  refine ⟨(C+2)*5^(k-2)*R,by positivity,?_⟩
  intro N ε q c u a b hN hε hε1 hkN hpow hq hu0 hu1 ha hb
  let A := logarithmicAmbientLeft N (c/q)
  let B := logarithmicAmbientRight N C (c/q)
  let M : ℝ := ((B-A+1 : ℤ) : ℝ)
  let H : ℤ := (Nat.floor (N^(ε/(2*(k : ℝ)))) : ℤ)
  let T := T0*N^(-ε/4)
  have hAB : A ≤ B := logarithmic_ambient_order N C (c/q)
  have hM : N ≤ M ∧ M ≤ (C+2)*N := logarithmic_ambient_length_bounds N C (c/q) hN hC
  have hMp : 0 < M := by linarith
  have hH := logarithmic_floor_shift_bounds N ε k hN hε1 hk hpow
  have hHN : H ≤ B-A+1 := by
    have hh : (H : ℝ) ≤ M := by exact hH.2.trans hM.1
    dsimp only [M] at hh
    exact_mod_cast hh
  have hT : 0 ≤ T := by dsimp [T]; positivity
  have hterminal : ∀ hs : List ℤ, hs.length = k-2 →
      (∀ h ∈ hs, 1 ≤ h ∧ h < H) → ∀ l r : ℤ, A ≤ l → r ≤ B →
      ‖∑ n ∈ Icc l r, Complex.exp
        ((mixedForwardDifference (hs.map (fun h : ℤ => (h : ℝ)))
          (fun y => u*Real.log (q*y+c)) (n : ℝ) : ℂ)*Complex.I)‖ ≤ M*T := by
    intro hs hlen hshifts l r hl hr
    by_cases hlr : l ≤ r
    · have hmap : ∀ h ∈ hs.map (fun h : ℤ => (h : ℝ)),
          1 ≤ h ∧ h ≤ (Nat.floor (N^(ε/(2*(k : ℝ)))) : ℝ) := by
        intro h hh
        obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hh
        have hz' := hshifts z hz
        dsimp only [H] at hz'
        constructor
        · exact_mod_cast hz'.1
        · exact_mod_cast hz'.2.le
      have hsum := logarithmic_shift_sum_le_scale N ε k hs hN hε1 hk hkN hlen
        (fun h hh => (hshifts h hh).2.le)
      have hbox : ∀ x ∈ Set.Icc (l : ℝ) ((r : ℝ)+1),
          N ≤ x+c/q ∧ x+c/q+(hs.map (fun h : ℤ => (h : ℝ))).sum ≤ (C+5)*N := by
        intro x hx
        have hlR : (A : ℝ) ≤ (l : ℝ) := by exact_mod_cast hl
        have hrR : (r : ℝ) ≤ (B : ℝ) := by exact_mod_cast hr
        exact logarithmic_ambient_box N C (c/q) _ x hN hC hsum
          ⟨hlR.trans hx.1,by linarith [hx.2]⟩
      have ht := hterm N ε (hs.map (fun h : ℤ => (h : ℝ))) q c u l r hN hε
        (by simpa only [List.length_map] using hlen) hmap hu0 hu1 hq hlr hbox
      calc
        _ ≤ T0*N*N^(-ε/4) := ht
        _ = N*T := by dsimp [T]; ring
        _ ≤ M*T := mul_le_mul_of_nonneg_right hM.1 hT
    · rw [Icc_eq_empty_of_lt (lt_of_not_ge hlr),sum_empty,norm_zero]
      exact mul_nonneg hMp.le hT
  obtain ⟨haA,hbB⟩ := logarithmic_ambient_interval_contains N C (c/q) a b hN hC ha hb
  have hi := integer_phase_iterated_van_der_corput A B H (k-2) T
    (fun y => u*Real.log (q*y+c)) hAB hH.1 hHN hT hterminal a b haA hbB
  have hTR : T ≤ R*N^(-(ε/4)) := by
    dsimp [T]
    rw [show -ε/4 = -(ε/4) by ring]
    have htR : T0 ≤ R := le_max_right _ _
    exact mul_le_mul_of_nonneg_right htR (by positivity)
  have hs := derivative_order_scalar_power_saving T R N ε k hN
    (by by_contra he; have he0 : ε = 0 := le_antisymm (le_of_not_gt he) hε
        simp only [he0,zero_div,Real.rpow_zero] at hpow; linarith) hk hR hpow hTR
  rw [derivative_decay_exponent_eq ε k hk] at hs
  have hs' : vanDerCorputScalarBound (H : ℝ) T (k-2) ≤
      5^(k-2)*R*N^(-(ε/((k : ℝ)*(2:ℝ)^(k-1)))) := by
    simpa only [H,Int.cast_natCast] using hs
  calc
    _ ≤ M*vanDerCorputScalarBound (H : ℝ) T (k-2) := hi
    _ ≤ M*(5^(k-2)*R*N^(-(ε/((k : ℝ)*(2:ℝ)^(k-1))))) :=
      mul_le_mul_of_nonneg_left hs' hMp.le
    _ ≤ ((C+2)*N)*(5^(k-2)*R*N^(-(ε/((k : ℝ)*(2:ℝ)^(k-1))))) :=
      mul_le_mul_of_nonneg_right hM.2 (by positivity)
    _ = _ := by ring
end Bounty
end
section
open Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_exceptional_time_span_le {R Y : ℝ} (hR : 0 ≤ R) (hRY : R ≤ Y)
    (hY : 2 ≤ Y) : ((2 * ⌈R⌉₊ + 2 : ℕ) : ℝ) ≤ 4 * Y := by
  push_cast
  have hc := Nat.ceil_lt_add_one hR
  linarith
end Bounty
end
end
