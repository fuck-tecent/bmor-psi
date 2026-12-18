import Conjectures.Erdos.P1057.Part069

universe u uA uE uF uG uJ uK uP uX uY v w z

section
open scoped Topology BigOperators Classical
open Filter Finset Real
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_nonempty_pattern_sum_exponent {c : ℝ} (hc : 0 < c)
    (J : ℕ) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (groups : Finset ℕ), groups ⊆ candidatePIndices c L →
      ∀ (ell : ℕ) (probes : groups → Finset (Fin J)) (r t : Finset groups),
      Disjoint r t → ∀ (D : ℝ) (F : RepeatedBigPrimePatternPair (ell := ell) probes r t → ℂ),
      (∀ ab, ‖F ab‖ ≤ L^(-(D+A))) → ‖∑ ab, F ab‖ ≤ L^(-D) := by
  obtain ⟨v,A,_hv,hA,hinputs⟩ := exists_candidate_shared_error_inputs hc J
  refine ⟨A*log 2+1,by positivity,?_⟩
  filter_upwards [hinputs,eventually_ge_atTop (2 : ℝ)] with L hinput hL
  intro groups hgroups ell probes r t hrt D F hF
  have hL0 : 0 < L := by linarith
  have hslots : ((J*Fintype.card groups : ℕ) : ℝ) ≤ A*log L := by
    simpa only [Fintype.card_coe] using (hinput groups hgroups).1
  have hcard := harmonic_pattern_card_power (ell := ell) probes r t hrt hL hA hslots
  have hpair : (Fintype.card (RepeatedBigPrimePatternPair (ell := ell) probes r t) : ℝ) ≤
      L^(A*log 2+1) := by
    simp only [RepeatedBigPrimePatternIndex,Fintype.card_sum,Fintype.card_unit,
      Nat.cast_add,Nat.cast_one] at hcard
    linarith
  calc
    ‖∑ ab, F ab‖ ≤ ∑ ab, ‖F ab‖ := norm_sum_le _ _
    _ ≤ ∑ _ab : RepeatedBigPrimePatternPair (ell := ell) probes r t,
        L^(-(D+(A*log 2+1))) := sum_le_sum (fun ab _ => hF ab)
    _ = (Fintype.card (RepeatedBigPrimePatternPair (ell := ell) probes r t) : ℝ)*
        L^(-(D+(A*log 2+1))) := by simp
    _ ≤ L^(A*log 2+1)*L^(-(D+(A*log 2+1))) :=
      mul_le_mul_of_nonneg_right hpair (rpow_nonneg hL0.le _)
    _ = L^(-D) := by rw [← rpow_add hL0]; congr 1; ring
end Bounty
open Finset Filter
open scoped Classical ComplexConjugate
namespace Bounty.WeakZeroFree
end Bounty.WeakZeroFree
open Finset Filter
open scoped Classical ComplexConjugate
namespace Bounty.WeakZeroFree
end Bounty.WeakZeroFree
open Finset Filter
open scoped Classical ComplexConjugate
namespace Bounty.WeakZeroFree
end Bounty.WeakZeroFree
open Finset Filter
open scoped Classical ComplexConjugate
namespace Bounty.WeakZeroFree
end Bounty.WeakZeroFree
namespace Bounty.WeakZeroFree
end Bounty.WeakZeroFree
end
section
open scoped Topology BigOperators Classical
open Finset Filter
open scoped Classical ComplexConjugate
namespace Bounty.WeakZeroFree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_actual_prime_original_harmonic_decay_uniform_window
    (hZeta : PrimitiveZeroFreeRightOf (23 / 24)) {c bWindow : ℝ}
    (hc : 0 < c) (hb : 0 < bWindow) :
    ∃ J₀ : ℕ, ∀ jStar : ℕ, J₀ < jStar →
      ∀ Kdet : ℝ, 0 ≤ Kdet → ∀ (D : ℝ) (J ell : ℕ) (B C R Kfull Tmod Sshift Cmod Sfreq W : ℝ),
      0 < ell → 0 ≤ B → 0 ≤ Kfull →
    ∃ S₀ : ℝ, 0 ≤ S₀ ∧ ∀ S : ℝ, S₀ ≤ S → ∀ᶠ L : ℝ in atTop,
      ∀ (rQ : ℕ) (hrQ : 0 < rQ) (hj : jStar ∈ candidateQIndices c L)
        (take : Fin ((candidateQIndices c L).card*rQ) → Bool)
        (hkeep : take ((candidateAllocationOrder c L rQ).symm
          (candidateRoughSlot c L rQ jStar hrQ hj)) = false)
        (ξ : ActiveAllocationIndex (candidateAllocationActive c L rQ jStar) → ℝ)
        (lo hi : ℕ) (κM ν₀ ν₁ : ℝ) (qM : ℕ) [NeZero qM] (χM : DirichletCharacter ℂ qM),
      0 ≤ κM → κM ≤ 1/50 → (qM : ℝ) ≤ L^Cmod → |ν₀| ≤ L^Sfreq → |ν₁| ≤ L^Sfreq →
      ∀ (σ : ℝ) (qQ : ℕ) [NeZero qQ] (χQ : DirichletCharacter ℂ qQ),
      (qQ : ℝ) ≤ L^Tmod → |σ| ≤ L^Sshift →
      let P := fun g : candidatePIndices c L => candidatePBand (c*L) g.val
      let mass := fun g => ∑ p ∈ P g, 1/(p : ℝ)
      let pool := (candidatePIndices c L).biUnion (candidatePBand (c*L))
      let α₀ := fun n => (typeIIRestrict (Ioc lo hi) (ambientPrimeTypeIIAlpha κM L S) n : ℂ)*
        (χM (n : ZMod qM)*typeIIPhase ν₀ n)
      let α₁ := fun n => (typeIIRestrict (Ioc lo hi) (ambientPrimeTypeIIAlpha κM L S) n : ℂ)*
        (χM (n : ZMod qM)*typeIIPhase ν₁ n)
      let β := fun n => if n ∈ candidateRoughBand c L jStar then typeIIPhase σ n*χQ (n : ZMod qQ) else 0
      let γ := fun n => conj (candidateResidualPrimeCoefficient c L rQ jStar hrQ hj
        take hkeep (candidateAllocationFourierTwist c L rQ jStar take ξ) n)
      ∀ (probes : candidatePIndices c L → Finset (Fin J)) (r t : Finset (candidatePIndices c L))
        (hrt : Disjoint r t),
      (∀ g ∈ r ∪ t, g.val ∈ candidateBigPIndices c L) →
      ∀ (ab : RepeatedBigPrimePatternPair (ell := ell) probes r t) (Q : ℕ), (Q : ℝ) ≤ L^R →
      ∀ U V : ℝ, Real.exp (bWindow*L) ≤ U → U ≤ Real.exp L →
        Real.exp (bWindow*L) ≤ V → V ≤ Real.exp L →
      ∀ k ∈ Icc (-(typeIIAdmissibleDeterminantBound L Kdet : ℤ)) (typeIIAdmissibleDeterminantBound L Kdet : ℤ),
      k ≠ 0 → (k.natAbs : ℝ) ≤ L^Kfull →
      ∀ j ∈ range (typeIISmoothDyadicCount L), ∀ a b : ℝ, |a| ≤ L^W →
      let Z := typeIISmoothDyadicScale U V (U*L^(-Kdet)) j
      ‖∑ aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t (.inr ab)),
        (physicalAuxMass mass (repeatedBigPrimePatternCut probes r t (.inr ab)) aux : ℂ)*
          physicalFreePositiveHarmonicMain P mass probes r t hrt Q (L^(-B)) (L^(-C)) (.inr ab) aux
            a b Z k pool α₀ β γ α₁ β γ‖ ≤ L^(-D) := by
  obtain ⟨J₀,hlocal⟩ := exists_actual_prime_cell_local_energy_decay hZeta hc (by linarith : 0 < bWindow/2)
  refine ⟨J₀,?_⟩
  intro jStar hjStar Kdet hKdet D J ell B C R Kfull Tmod Sshift Cmod Sfreq W hell hB hKfull
  obtain ⟨_q,_hq,S₀,hS₀,hloc⟩ := hlocal jStar hjStar ((D+1)+2*(B+C+2*R+2)+2)
    J ell 0 Kfull Tmod Sshift Cmod Sfreq (max W 2) hKfull
  refine ⟨S₀,hS₀,?_⟩
  intro S hS
  obtain ⟨v,_m,hv,_hm,hmarked⟩ := exists_candidate_marked_error_inputs hc (ell+J)
  filter_upwards [hloc S hS,
    eventually_physical_free_harmonic_inr_of_peeled_central hc hb hKdet (by norm_num : (0 : ℝ) < 1)
      J ell 0 D B C R hB,
    eventually_original_cell_central_transfer hc hb hKdet J,
    eventually_actual_prime_source_factor_properties hc S (hS₀.trans hS),
    eventually_actual_remaining_factor_properties hc,
    eventually_candidate_small_group_outside_big hc, hmarked,
    eventually_candidate_subset_product_range hc (by norm_num : (0 : ℝ) < 1) J,
    eventually_ge_atTop (8 : ℝ)] with L hcell hmain htransfer hfactor hremain hsmall hmark hrange hL
  intro rQ hrQ hj take hkeep ξ lo hi κM ν₀ ν₁ qM _ χM hκM hκmax hqM hν₀ hν₁
    σ qQ _ χQ hqQ hσ P mass pool α₀ α₁ β γ probes r t hrt hbig ab Q hQ
    U V hUlo hUhi hVlo hVhi k hk hk0 hkfull j hjd a b ha Z
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hα₀ := hfactor κM hκM hκmax (Ioc lo hi) qM χM ν₀
  have hα₁ := hfactor κM hκM hκmax (Ioc lo hi) qM χM ν₁
  have hθ (n : ℕ) : ‖typeIIPhase σ n*χQ (n : ZMod qQ)‖ ≤ 1 := by
    rw [norm_mul,typeIIPhase_norm,one_mul]
    exact χQ.norm_le_one _
  have hβγ := hremain rQ jStar hrQ hj take hkeep ξ _ hθ
  have hmass : ∀ g, 0 < mass g := fun g => hv.trans_le ((hmark _ (subset_refl _)).2 g)
  obtain ⟨g,hgsmall,hg⟩ := hsmall (r ∪ t) hbig
  have hAsub := ((clean_mem_nonempty_subsets _ _).mp ab.1.property).2
  have hAne := Finset.nonempty_iff_ne_empty.mpr (((clean_mem_nonempty_subsets _ _).mp ab.1.property).1)
  have hBsub := ((clean_mem_nonempty_subsets _ _).mp ab.2.property).2
  have hBne := Finset.nonempty_iff_ne_empty.mpr (((clean_mem_nonempty_subsets _ _).mp ab.2.property).1)
  have hκ := actual_pattern_peel_mark probes r t ab.1.val ab.2.val hAsub hBsub g hg hell
  have hlog (s : Finset (candidatePIndices c L))
      (A : Finset (RepeatedBigFlatIndex (candidatePIndices c L) J ell))
      (hA : A ⊆ s.sigma (repeatedBigPrimeProbeSlots probes)) (hne : A.Nonempty)
      (x : ∀ i : A, P i.val.1) :
      0 ≤ Real.log (∏ i, (x i).val : ℕ) ∧ Real.log (∏ i, (x i).val : ℕ) ≤ L := by
    obtain ⟨hlo,hhi⟩ := hrange _ (subset_refl _) ell probes s A hA hne x
    have hp : (1 : ℝ) ≤ (∏ i, (x i).val : ℕ) :=
      (Real.one_le_exp (Real.rpow_nonneg hL0.le _)).trans hlo
    exact ⟨Real.log_nonneg hp,(Real.log_le_iff_le_exp (zero_lt_one.trans_le hp)).mpr
      (by simpa only [one_mul] using hhi)⟩
  apply hmain probes r t hrt ab g (ell-1) hκ hg hmass Q hQ
    (hlog r ab.1.val hAsub hAne) (hlog t ab.2.val hBsub hBne)
    pool (fun g p hp => mem_biUnion.mpr ⟨g.val,g.property,hp⟩)
    α₀ β γ α₁ β γ hα₀.2 hβγ.2.1 hα₁.2 hβγ.2.1
    (by simpa only [Real.rpow_zero] using hα₀.1)
    (by simpa only [Real.rpow_zero] using hβγ.1)
    (by simpa only [Real.rpow_zero] using hβγ.2.2)
    (by simpa only [Real.rpow_zero] using hα₁.1)
    (by simpa only [Real.rpow_zero] using hβγ.1)
    (by simpa only [Real.rpow_zero] using hβγ.2.2)
    U V hUlo hUhi hVlo hVhi k hk j hjd a b
  intro d _ χ e _ ψ v hv
  let hvPair := repeated_big_prime_pattern_pair_valid probes r t hrt ab
  have hA : ∀ i ∈ ab.1.val, i.1 ∈ r ∪ t := fun _ hi =>
    mem_union_left t (mem_sigma.mp (hAsub hi)).1
  have hB' : ∀ i ∈ ab.2.val, i.1 ∈ r ∪ t := fun _ hi =>
    mem_union_right r (mem_sigma.mp (hBsub hi)).1
  let b₀ := fun u => star (primeProductCellCharacter (fun i : ab.2.val => P i.val.1) (L^(-B)) e ψ
    (physicalSelectedPrimeRestriction ab.1.val ab.2.val ab.2.val subset_union_right (r ∪ t) hB' u))
  let b₁ := fun u => primeProductCellCharacter (fun i : ab.1.val => P i.val.1) (L^(-B)) d χ
    (physicalSelectedPrimeRestriction ab.1.val ab.2.val ab.1.val subset_union_left (r ∪ t) hA u)
  have hb₀ : ∀ u, ‖b₀ u‖ ≤ L^(0 : ℝ) := by
    intro u
    dsimp only [b₀]
    rw [norm_star,Real.rpow_zero]
    exact prime_product_cell_character_norm _ _ _ _ _
  have hb₁ : ∀ u, ‖b₁ u‖ ≤ L^(0 : ℝ) := by
    intro u
    rw [Real.rpow_zero]
    exact prime_product_cell_character_norm _ _ _ _ _
  have hh : 0 < L^(-B) := Real.rpow_pos_of_pos hL0 _
  have hh1 : L^(-B) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  apply htransfer (candidatePIndices c L) (subset_refl _) ell ab.1.val ab.2.val
    (repeated_big_active_pair_avoids_tail hvPair.1 hvPair.2.1) hvPair.2.2
    U V hUlo hUhi hVlo hVhi k hk j hjd Q (L^(-B)) hh hh1 d e χ ψ a b v _ _ _
  intro hZ hYlog hproduct
  have hav : |a| ≤ L^(max W 2) := ha.trans (Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _))
  have hvL : |v| ≤ L := by simpa only [Real.norm_eq_abs,Real.rpow_one] using hv
  have hvv : |2*Real.pi*v| ≤ L^(max W 2) := by
    calc
      _ = |2*Real.pi| * |v| := abs_mul _ _
      _ ≤ 8*L := mul_le_mul (by rw [abs_of_pos (by positivity)]; linarith [Real.pi_lt_four])
        hvL (abs_nonneg _) (by norm_num)
      _ ≤ L^(2 : ℝ) := by norm_num; nlinarith
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 (le_max_right _ _)
  have hAbig := actual_pattern_group_witness probes r ab.1.val hAsub hAne
    (fun g : candidatePIndices c L => g.val ∈ candidateBigPIndices c L)
    (fun g hg => hbig g (mem_union_left t hg))
  simpa only [physicalPrimeCellAuxCoeff,harmonicCellProductScale,Z,b₀,b₁,α₀,α₁,β,γ,pool,starRingEnd_apply,mul_assoc] using
    hcell rQ hrQ hj take hkeep ξ (repeatedBigAuxCut ab.1.val ab.2.val) (r ∪ t) g (ell-1) hκ hg hgsmall
      b₀ b₁ hb₀ hb₁
      lo hi κM ν₀ ν₁ qM χM hκM hκmax hqM hν₀ hν₁ σ qQ χQ hqQ hσ
      (candidatePIndices c L) (subset_refl _) probes r t ab.1.val ab.2.val hAsub hAne hBsub hBne hAbig
      (repeated_big_active_pair_avoids_tail hvPair.1 hvPair.2.1) hvPair.2.2 k hk0 hkfull
      Q (L^(-B)) hh hh1 d e χ ψ a b v Z hZ hav hvv hYlog hproduct
end Bounty.WeakZeroFree
open Finset Filter
open scoped Classical ComplexConjugate
namespace Bounty.WeakZeroFree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_actual_rough_original_harmonic_decay_uniform_window
    (hZeta : PrimitiveZeroFreeRightOf (23 / 24)) {c bWindow γrough vMax ρ : ℝ}
    (hc : 0 < c) (hb : 0 < bWindow)
    (hγrough : 0 < γrough) (hvMax : vMax < 1) (hρ : 0 < ρ) :
    ∃ J₀ : ℕ, ∀ jStar : ℕ, J₀ < jStar →
      ∀ Kdet : ℝ, 0 ≤ Kdet → ∀ (D : ℝ) (J ell : ℕ) (B C R Kfull Tmod Sshift Cmod Sfreq W : ℝ),
      0 < ell → 0 ≤ B → 0 ≤ Kfull →
    ∃ S₀ : ℝ, 0 ≤ S₀ ∧ ∀ S : ℝ, S₀ ≤ S → ∀ᶠ L : ℝ in atTop,
      ∀ (rQ : ℕ) (hrQ : 0 < rQ) (hj : jStar ∈ candidateQIndices c L)
        (take : Fin ((candidateQIndices c L).card*rQ) → Bool)
        (hkeep : take ((candidateAllocationOrder c L rQ).symm
          (candidateRoughSlot c L rQ jStar hrQ hj)) = false)
        (ξ : ActiveAllocationIndex (candidateAllocationActive c L rQ jStar) → ℝ)
        (lo hi : ℕ) (aM vM ν₀ ν₁ : ℝ) (qM : ℕ) [NeZero qM] (χM : DirichletCharacter ℂ qM),
      vM ≤ vMax → (qM : ℝ) ≤ L^Cmod → |ν₀| ≤ L^Sfreq → |ν₁| ≤ L^Sfreq →
      ∀ (σ : ℝ) (qQ : ℕ) [NeZero qQ] (χQ : DirichletCharacter ℂ qQ),
      (qQ : ℝ) ≤ L^Tmod → |σ| ≤ L^Sshift →
      let P := fun g : candidatePIndices c L => candidatePBand (c*L) g.val
      let mass := fun g => ∑ p ∈ P g, 1/(p : ℝ)
      let pool := (candidatePIndices c L).biUnion (candidatePBand (c*L))
      let α₀ := fun n => (typeIIRestrict (Ioc lo hi) (ambientRoughIntervalTypeIIAlpha γrough L S aM vM) n : ℂ)*
        (χM (n : ZMod qM)*typeIIPhase ν₀ n)
      let α₁ := fun n => (typeIIRestrict (Ioc lo hi) (ambientRoughIntervalTypeIIAlpha γrough L S aM vM) n : ℂ)*
        (χM (n : ZMod qM)*typeIIPhase ν₁ n)
      let β := fun n => if n ∈ candidateRoughBand c L jStar then typeIIPhase σ n*χQ (n : ZMod qQ) else 0
      let γ := fun n => conj (candidateResidualPrimeCoefficient c L rQ jStar hrQ hj
        take hkeep (candidateAllocationFourierTwist c L rQ jStar take ξ) n)
      ∀ (probes : candidatePIndices c L → Finset (Fin J)) (r t : Finset (candidatePIndices c L))
        (hrt : Disjoint r t),
      (∀ g ∈ r ∪ t, g.val ∈ candidateBigPIndices c L) →
      ∀ (ab : RepeatedBigPrimePatternPair (ell := ell) probes r t) (Q : ℕ), (Q : ℝ) ≤ L^R →
      ∀ U V : ℝ, Real.exp (bWindow*L) ≤ U → U ≤ Real.exp L →
        Real.exp (bWindow*L) ≤ V → V ≤ Real.exp L →
      ∀ k ∈ Icc (-(typeIIAdmissibleDeterminantBound L Kdet : ℤ)) (typeIIAdmissibleDeterminantBound L Kdet : ℤ),
      k ≠ 0 → (k.natAbs : ℝ) ≤ L^Kfull →
      ∀ j ∈ range (typeIISmoothDyadicCount L), ∀ a b : ℝ, |a| ≤ L^W →
      let Z := typeIISmoothDyadicScale U V (U*L^(-Kdet)) j
      ‖∑ aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t (.inr ab)),
        (physicalAuxMass mass (repeatedBigPrimePatternCut probes r t (.inr ab)) aux : ℂ)*
          physicalFreePositiveHarmonicMain P mass probes r t hrt Q (L^(-B)) (L^(-C)) (.inr ab) aux
            a b Z k pool α₀ β γ α₁ β γ‖ ≤ L^(-D) := by
  obtain ⟨J₀,hlocal⟩ := exists_actual_rough_cell_local_energy_decay hZeta hc (by linarith : 0 < bWindow/2) hγrough hvMax hρ
  refine ⟨J₀,?_⟩
  intro jStar hjStar Kdet hKdet D J ell B C R Kfull Tmod Sshift Cmod Sfreq W hell hB hKfull
  obtain ⟨_q,_hq,S₀,hS₀,hloc⟩ := hlocal jStar hjStar ((D+1)+2*(B+C+2*R+2)+2)
    J ell 0 Kfull Tmod Sshift Cmod Sfreq (max W 2) hKfull
  refine ⟨S₀,hS₀,?_⟩
  intro S hS
  obtain ⟨v,_m,hv,_hm,hmarked⟩ := exists_candidate_marked_error_inputs hc (ell+J)
  filter_upwards [hloc S hS,
    eventually_physical_free_harmonic_inr_of_peeled_central hc hb hKdet (by norm_num : (0 : ℝ) < 1)
      J ell 0 D B C R hB,
    eventually_original_cell_central_transfer hc hb hKdet J,
    eventually_actual_rough_source_factor_properties hc hγrough,
    eventually_actual_remaining_factor_properties hc,
    eventually_candidate_small_group_outside_big hc, hmarked,
    eventually_candidate_subset_product_range hc (by norm_num : (0 : ℝ) < 1) J,
    eventually_ge_atTop (8 : ℝ)] with L hcell hmain htransfer hfactor hremain hsmall hmark hrange hL
  intro rQ hrQ hj take hkeep ξ lo hi aM vM ν₀ ν₁ qM _ χM hvM hqM hν₀ hν₁
    σ qQ _ χQ hqQ hσ P mass pool α₀ α₁ β γ probes r t hrt hbig ab Q hQ
    U V hUlo hUhi hVlo hVhi k hk hk0 hkfull j hjd a b ha Z
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hα₀ := hfactor S aM vM (Ioc lo hi) qM χM ν₀
  have hα₁ := hfactor S aM vM (Ioc lo hi) qM χM ν₁
  have hθ (n : ℕ) : ‖typeIIPhase σ n*χQ (n : ZMod qQ)‖ ≤ 1 := by
    rw [norm_mul,typeIIPhase_norm,one_mul]
    exact χQ.norm_le_one _
  have hβγ := hremain rQ jStar hrQ hj take hkeep ξ _ hθ
  have hmass : ∀ g, 0 < mass g := fun g => hv.trans_le ((hmark _ (subset_refl _)).2 g)
  obtain ⟨g,hgsmall,hg⟩ := hsmall (r ∪ t) hbig
  have hAsub := ((clean_mem_nonempty_subsets _ _).mp ab.1.property).2
  have hAne := Finset.nonempty_iff_ne_empty.mpr (((clean_mem_nonempty_subsets _ _).mp ab.1.property).1)
  have hBsub := ((clean_mem_nonempty_subsets _ _).mp ab.2.property).2
  have hBne := Finset.nonempty_iff_ne_empty.mpr (((clean_mem_nonempty_subsets _ _).mp ab.2.property).1)
  have hκ := actual_pattern_peel_mark probes r t ab.1.val ab.2.val hAsub hBsub g hg hell
  have hlog (s : Finset (candidatePIndices c L))
      (A : Finset (RepeatedBigFlatIndex (candidatePIndices c L) J ell))
      (hA : A ⊆ s.sigma (repeatedBigPrimeProbeSlots probes)) (hne : A.Nonempty)
      (x : ∀ i : A, P i.val.1) :
      0 ≤ Real.log (∏ i, (x i).val : ℕ) ∧ Real.log (∏ i, (x i).val : ℕ) ≤ L := by
    obtain ⟨hlo,hhi⟩ := hrange _ (subset_refl _) ell probes s A hA hne x
    have hp : (1 : ℝ) ≤ (∏ i, (x i).val : ℕ) :=
      (Real.one_le_exp (Real.rpow_nonneg hL0.le _)).trans hlo
    exact ⟨Real.log_nonneg hp,(Real.log_le_iff_le_exp (zero_lt_one.trans_le hp)).mpr
      (by simpa only [one_mul] using hhi)⟩
  apply hmain probes r t hrt ab g (ell-1) hκ hg hmass Q hQ
    (hlog r ab.1.val hAsub hAne) (hlog t ab.2.val hBsub hBne)
    pool (fun g p hp => mem_biUnion.mpr ⟨g.val,g.property,hp⟩)
    α₀ β γ α₁ β γ hα₀.2 hβγ.2.1 hα₁.2 hβγ.2.1
    (by simpa only [Real.rpow_zero] using hα₀.1)
    (by simpa only [Real.rpow_zero] using hβγ.1)
    (by simpa only [Real.rpow_zero] using hβγ.2.2)
    (by simpa only [Real.rpow_zero] using hα₁.1)
    (by simpa only [Real.rpow_zero] using hβγ.1)
    (by simpa only [Real.rpow_zero] using hβγ.2.2)
    U V hUlo hUhi hVlo hVhi k hk j hjd a b
  intro d _ χ e _ ψ v hv
  let hvPair := repeated_big_prime_pattern_pair_valid probes r t hrt ab
  have hA : ∀ i ∈ ab.1.val, i.1 ∈ r ∪ t := fun _ hi =>
    mem_union_left t (mem_sigma.mp (hAsub hi)).1
  have hB' : ∀ i ∈ ab.2.val, i.1 ∈ r ∪ t := fun _ hi =>
    mem_union_right r (mem_sigma.mp (hBsub hi)).1
  let b₀ := fun u => star (primeProductCellCharacter (fun i : ab.2.val => P i.val.1) (L^(-B)) e ψ
    (physicalSelectedPrimeRestriction ab.1.val ab.2.val ab.2.val subset_union_right (r ∪ t) hB' u))
  let b₁ := fun u => primeProductCellCharacter (fun i : ab.1.val => P i.val.1) (L^(-B)) d χ
    (physicalSelectedPrimeRestriction ab.1.val ab.2.val ab.1.val subset_union_left (r ∪ t) hA u)
  have hb₀ : ∀ u, ‖b₀ u‖ ≤ L^(0 : ℝ) := by
    intro u
    dsimp only [b₀]
    rw [norm_star,Real.rpow_zero]
    exact prime_product_cell_character_norm _ _ _ _ _
  have hb₁ : ∀ u, ‖b₁ u‖ ≤ L^(0 : ℝ) := by
    intro u
    rw [Real.rpow_zero]
    exact prime_product_cell_character_norm _ _ _ _ _
  have hh : 0 < L^(-B) := Real.rpow_pos_of_pos hL0 _
  have hh1 : L^(-B) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (by linarith)
  apply htransfer (candidatePIndices c L) (subset_refl _) ell ab.1.val ab.2.val
    (repeated_big_active_pair_avoids_tail hvPair.1 hvPair.2.1) hvPair.2.2
    U V hUlo hUhi hVlo hVhi k hk j hjd Q (L^(-B)) hh hh1 d e χ ψ a b v _ _ _
  intro hZ hYlog hproduct
  have hav : |a| ≤ L^(max W 2) := ha.trans (Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _))
  have hvL : |v| ≤ L := by simpa only [Real.norm_eq_abs,Real.rpow_one] using hv
  have hvv : |2*Real.pi*v| ≤ L^(max W 2) := by
    calc
      _ = |2*Real.pi| * |v| := abs_mul _ _
      _ ≤ 8*L := mul_le_mul (by rw [abs_of_pos (by positivity)]; linarith [Real.pi_lt_four])
        hvL (abs_nonneg _) (by norm_num)
      _ ≤ L^(2 : ℝ) := by norm_num; nlinarith
      _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hL1 (le_max_right _ _)
  have hAbig := actual_pattern_group_witness probes r ab.1.val hAsub hAne
    (fun g : candidatePIndices c L => g.val ∈ candidateBigPIndices c L)
    (fun g hg => hbig g (mem_union_left t hg))
  simpa only [physicalPrimeCellAuxCoeff,harmonicCellProductScale,Z,b₀,b₁,α₀,α₁,β,γ,pool,starRingEnd_apply,mul_assoc] using
    hcell rQ hrQ hj take hkeep ξ (repeatedBigAuxCut ab.1.val ab.2.val) (r ∪ t) g (ell-1) hκ hg hgsmall
      b₀ b₁ hb₀ hb₁
      lo hi aM vM ν₀ ν₁ qM χM hvM hqM hν₀ hν₁ σ qQ χQ hqQ hσ
      (candidatePIndices c L) (subset_refl _) probes r t ab.1.val ab.2.val hAsub hAne hBsub hBne hAbig
      (repeated_big_active_pair_avoids_tail hvPair.1 hvPair.2.1) hvPair.2.2 k hk0 hkfull
      Q (L^(-B)) hh hh1 d e χ ψ a b v Z hZ hav hvv hYlog hproduct
end Bounty.WeakZeroFree
open Finset Filter
open scoped Classical ComplexConjugate
namespace Bounty.WeakZeroFree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_actual_prime_comparison_harmonic_decay_uniform_window
    (hZeta : PrimitiveZeroFreeRightOf (23 / 24)) {c bWindow : ℝ}
    (hc : 0 < c) (hb : 0 < bWindow) :
    ∃ J₀ : ℕ, ∀ jStar : ℕ, J₀ < jStar →
      ∀ Kdet : ℝ, 0 ≤ Kdet → ∀ (D : ℝ) (J ell : ℕ) (B C R Kfull Tmod Sshift Cmod Sfreq W : ℝ),
      0 < ell → 0 ≤ B → 0 ≤ Kfull →
    ∃ S₀ : ℝ, 0 ≤ S₀ ∧ ∀ S : ℝ, S₀ ≤ S → ∀ᶠ L : ℝ in atTop,
      ∀ (rQ : ℕ) (hrQ : 0 < rQ) (hj : jStar ∈ candidateQIndices c L)
        (take : Fin ((candidateQIndices c L).card*rQ) → Bool)
        (hkeep : take ((candidateAllocationOrder c L rQ).symm
          (candidateRoughSlot c L rQ jStar hrQ hj)) = false)
        (ξ : ActiveAllocationIndex (candidateAllocationActive c L rQ jStar) → ℝ)
        (lo hi : ℕ) (κM ν₀ ν₁ : ℝ) (qM : ℕ) [NeZero qM] (χM : DirichletCharacter ℂ qM),
      0 ≤ κM → κM ≤ 1/50 → (qM : ℝ) ≤ L^Cmod → |ν₀| ≤ L^Sfreq → |ν₁| ≤ L^Sfreq →
      ∀ (σ : ℝ) (qQ : ℕ) [NeZero qQ] (χQ : DirichletCharacter ℂ qQ),
      (qQ : ℝ) ≤ L^Tmod → |σ| ≤ L^Sshift →
      let P := fun g : candidatePIndices c L => candidatePBand (c*L) g.val
      let mass := fun g => ∑ p ∈ P g, 1/(p : ℝ)
      let pool := (candidatePIndices c L).biUnion (candidatePBand (c*L))
      let α₀ := fun n => (typeIIRestrict (Ioc lo hi) (ambientPrimeTypeIIAlpha κM L S) n : ℂ)*
        (χM (n : ZMod qM)*typeIIPhase ν₀ n)
      let α₁ := fun n => (typeIIRestrict (Ioc lo hi) (ambientPrimeTypeIIAlpha κM L S) n : ℂ)*
        (χM (n : ZMod qM)*typeIIPhase ν₁ n)
      let β := fun n => if n ∈ candidateRoughBand c L jStar then typeIIPhase σ n*χQ (n : ZMod qQ) else 0
      let γ := fun n => conj (candidateResidualPrimeCoefficient c L rQ jStar hrQ hj
        take hkeep (candidateAllocationFourierTwist c L rQ jStar take ξ) n)
      ∀ (probes : candidatePIndices c L → Finset (Fin J)) (r t : Finset (candidatePIndices c L))
        (hrt : Disjoint r t),
      (∀ g ∈ r ∪ t, g.val ∈ candidateBigPIndices c L) →
      ∀ (Q : ℕ), (Q : ℝ) ≤ L^R →
      ∀ U V : ℝ, Real.exp (bWindow*L) ≤ U → U ≤ Real.exp L →
        Real.exp (bWindow*L) ≤ V → V ≤ Real.exp L →
      ∀ k ∈ Icc (-(typeIIAdmissibleDeterminantBound L Kdet : ℤ)) (typeIIAdmissibleDeterminantBound L Kdet : ℤ),
      k ≠ 0 → (k.natAbs : ℝ) ≤ L^Kfull →
      ∀ j ∈ range (typeIISmoothDyadicCount L), ∀ a b : ℝ, |a| ≤ L^W →
      let Z := typeIISmoothDyadicScale U V (U*L^(-Kdet)) j
      ‖(∑ i : RepeatedBigPrimePatternIndex (ell := ell) probes r t,
        ∑ aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t i),
          (physicalAuxMass mass (repeatedBigPrimePatternCut probes r t i) aux : ℂ)*
            physicalPositiveHarmonicDifference P mass probes r t hrt Q (L^(-B)) (L^(-C)) i aux
              a b Z k pool α₀ β γ α₁ β γ) +
        (∑ ab : RepeatedBigPrimePatternPair (ell := ell) probes r t,
        ∑ aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t (.inr ab)),
        (physicalAuxMass mass (repeatedBigPrimePatternCut probes r t (.inr ab)) aux : ℂ)*
          physicalFreePositiveHarmonicMain P mass probes r t hrt Q (L^(-B)) (L^(-C)) (.inr ab) aux
            a b Z k pool α₀ β γ α₁ β γ)‖ ≤ L^(-D) := by
  obtain ⟨J₀,hbase⟩ := exists_actual_prime_original_harmonic_decay_uniform_window hZeta hc hb
  refine ⟨J₀,?_⟩
  intro jStar hjStar Kdet hKdet D J ell B C R Kfull Tmod Sshift Cmod Sfreq W hell hB hKfull
  obtain ⟨A,_hA,hsum⟩ := exists_candidate_nonempty_pattern_sum_exponent hc J
  obtain ⟨S₀,hS₀,hdecay⟩ := hbase jStar hjStar Kdet hKdet (D+1+A) J ell B C R Kfull Tmod Sshift
    Cmod Sfreq W hell hB hKfull
  refine ⟨S₀,hS₀,?_⟩
  intro S hS
  filter_upwards [hdecay S hS,hsum,
    eventually_candidate_pattern_harmonic_decay hc hb hKdet
      (le_max_right R 0) (le_max_right C 0) J ell 0 (D+1),
    eventually_actual_prime_source_factor_properties hc S (hS₀.trans hS),
    eventually_actual_remaining_factor_properties hc,
    eventually_ge_atTop (2 : ℝ)] with L hdec hsumL herror hfactor hremain hL
  intro rQ hrQ hj take hkeep ξ lo hi κM ν₀ ν₁ qM _ χM hκM hκmax hqM hν₀ hν₁
    σ qQ _ χQ hqQ hσ P mass pool α₀ α₁ β γ probes r t hrt hbig Q hQ
    U V hUlo hUhi hVlo hVhi k hk hk0 hkfull j hjd a b ha Z
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hα₀ := hfactor κM hκM hκmax (Ioc lo hi) qM χM ν₀
  have hα₁ := hfactor κM hκM hκmax (Ioc lo hi) qM χM ν₁
  have hθ (n : ℕ) : ‖typeIIPhase σ n*χQ (n : ZMod qQ)‖ ≤ 1 := by
    rw [norm_mul,typeIIPhase_norm,one_mul]
    exact χQ.norm_le_one _
  have hβγ := hremain rQ jStar hrQ hj take hkeep ξ _ hθ
  have hQ' : (Q : ℝ) ≤ L^(max R 0) :=
    hQ.trans (Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _))
  have hξ : L^(-(max C 0)) ≤ L^(-C) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (neg_le_neg (le_max_left _ _))
  have he := herror (candidatePIndices c L) (subset_refl _) probes r t hrt Q (L^(-B)) (L^(-C))
    hQ' hξ a b pool (fun g p hp => mem_biUnion.mpr ⟨g.val,g.property,hp⟩)
    α₀ β γ α₁ β γ
    (by simpa only [Real.rpow_zero] using hα₀.1)
    (by simpa only [Real.rpow_zero] using hβγ.1)
    (by simpa only [Real.rpow_zero] using hβγ.2.2)
    (by simpa only [Real.rpow_zero] using hα₁.1)
    (by simpa only [Real.rpow_zero] using hβγ.1)
    (by simpa only [Real.rpow_zero] using hβγ.2.2)
    U V hUlo hUhi hVlo hVhi k hk j hjd
  have hc' := hsumL (candidatePIndices c L) (subset_refl _) ell probes r t hrt (D+1)
    (fun ab => ∑ aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t (.inr ab)),
      (physicalAuxMass mass (repeatedBigPrimePatternCut probes r t (.inr ab)) aux : ℂ)*
        physicalFreePositiveHarmonicMain P mass probes r t hrt Q (L^(-B)) (L^(-C)) (.inr ab) aux
          a b Z k pool α₀ β γ α₁ β γ)
    (fun ab => hdec rQ hrQ hj take hkeep ξ lo hi κM ν₀ ν₁ qM χM hκM hκmax hqM hν₀ hν₁
      σ qQ χQ hqQ hσ probes r t hrt hbig ab Q hQ
      U V hUlo hUhi hVlo hVhi k hk hk0 hkfull j hjd a b ha)
  calc
    _ ≤ L^(-(D+1)) + L^(-(D+1)) :=
      (norm_add_le _ _).trans (Erdos1057Adapter.rootAddLeAdd he hc')
    _ = 2*L^(-(D+1)) := by ring
    _ ≤ L*L^(-(D+1)) := mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hL0.le _)
    _ = L^(-D) := by
      nth_rw 1 [← Real.rpow_one L]
      rw [← Real.rpow_add hL0]
      congr 1
      ring
end Bounty.WeakZeroFree
open Finset Filter
open scoped Classical ComplexConjugate
namespace Bounty.WeakZeroFree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_actual_rough_comparison_harmonic_decay_uniform_window
    (hZeta : PrimitiveZeroFreeRightOf (23 / 24)) {c bWindow γrough vMax ρ : ℝ}
    (hc : 0 < c) (hb : 0 < bWindow)
    (hγrough : 0 < γrough) (hvMax : vMax < 1) (hρ : 0 < ρ) :
    ∃ J₀ : ℕ, ∀ jStar : ℕ, J₀ < jStar →
      ∀ Kdet : ℝ, 0 ≤ Kdet → ∀ (D : ℝ) (J ell : ℕ) (B C R Kfull Tmod Sshift Cmod Sfreq W : ℝ),
      0 < ell → 0 ≤ B → 0 ≤ Kfull →
    ∃ S₀ : ℝ, 0 ≤ S₀ ∧ ∀ S : ℝ, S₀ ≤ S → ∀ᶠ L : ℝ in atTop,
      ∀ (rQ : ℕ) (hrQ : 0 < rQ) (hj : jStar ∈ candidateQIndices c L)
        (take : Fin ((candidateQIndices c L).card*rQ) → Bool)
        (hkeep : take ((candidateAllocationOrder c L rQ).symm
          (candidateRoughSlot c L rQ jStar hrQ hj)) = false)
        (ξ : ActiveAllocationIndex (candidateAllocationActive c L rQ jStar) → ℝ)
        (lo hi : ℕ) (aM vM ν₀ ν₁ : ℝ) (qM : ℕ) [NeZero qM] (χM : DirichletCharacter ℂ qM),
      vM ≤ vMax → (qM : ℝ) ≤ L^Cmod → |ν₀| ≤ L^Sfreq → |ν₁| ≤ L^Sfreq →
      ∀ (σ : ℝ) (qQ : ℕ) [NeZero qQ] (χQ : DirichletCharacter ℂ qQ),
      (qQ : ℝ) ≤ L^Tmod → |σ| ≤ L^Sshift →
      let P := fun g : candidatePIndices c L => candidatePBand (c*L) g.val
      let mass := fun g => ∑ p ∈ P g, 1/(p : ℝ)
      let pool := (candidatePIndices c L).biUnion (candidatePBand (c*L))
      let α₀ := fun n => (typeIIRestrict (Ioc lo hi) (ambientRoughIntervalTypeIIAlpha γrough L S aM vM) n : ℂ)*
        (χM (n : ZMod qM)*typeIIPhase ν₀ n)
      let α₁ := fun n => (typeIIRestrict (Ioc lo hi) (ambientRoughIntervalTypeIIAlpha γrough L S aM vM) n : ℂ)*
        (χM (n : ZMod qM)*typeIIPhase ν₁ n)
      let β := fun n => if n ∈ candidateRoughBand c L jStar then typeIIPhase σ n*χQ (n : ZMod qQ) else 0
      let γ := fun n => conj (candidateResidualPrimeCoefficient c L rQ jStar hrQ hj
        take hkeep (candidateAllocationFourierTwist c L rQ jStar take ξ) n)
      ∀ (probes : candidatePIndices c L → Finset (Fin J)) (r t : Finset (candidatePIndices c L))
        (hrt : Disjoint r t),
      (∀ g ∈ r ∪ t, g.val ∈ candidateBigPIndices c L) →
      ∀ (Q : ℕ), (Q : ℝ) ≤ L^R →
      ∀ U V : ℝ, Real.exp (bWindow*L) ≤ U → U ≤ Real.exp L →
        Real.exp (bWindow*L) ≤ V → V ≤ Real.exp L →
      ∀ k ∈ Icc (-(typeIIAdmissibleDeterminantBound L Kdet : ℤ)) (typeIIAdmissibleDeterminantBound L Kdet : ℤ),
      k ≠ 0 → (k.natAbs : ℝ) ≤ L^Kfull →
      ∀ j ∈ range (typeIISmoothDyadicCount L), ∀ a b : ℝ, |a| ≤ L^W →
      let Z := typeIISmoothDyadicScale U V (U*L^(-Kdet)) j
      ‖(∑ i : RepeatedBigPrimePatternIndex (ell := ell) probes r t,
        ∑ aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t i),
          (physicalAuxMass mass (repeatedBigPrimePatternCut probes r t i) aux : ℂ)*
            physicalPositiveHarmonicDifference P mass probes r t hrt Q (L^(-B)) (L^(-C)) i aux
              a b Z k pool α₀ β γ α₁ β γ) +
        (∑ ab : RepeatedBigPrimePatternPair (ell := ell) probes r t,
        ∑ aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t (.inr ab)),
        (physicalAuxMass mass (repeatedBigPrimePatternCut probes r t (.inr ab)) aux : ℂ)*
          physicalFreePositiveHarmonicMain P mass probes r t hrt Q (L^(-B)) (L^(-C)) (.inr ab) aux
            a b Z k pool α₀ β γ α₁ β γ)‖ ≤ L^(-D) := by
  obtain ⟨J₀,hbase⟩ := exists_actual_rough_original_harmonic_decay_uniform_window hZeta hc hb hγrough hvMax hρ
  refine ⟨J₀,?_⟩
  intro jStar hjStar Kdet hKdet D J ell B C R Kfull Tmod Sshift Cmod Sfreq W hell hB hKfull
  obtain ⟨A,_hA,hsum⟩ := exists_candidate_nonempty_pattern_sum_exponent hc J
  obtain ⟨S₀,hS₀,hdecay⟩ := hbase jStar hjStar Kdet hKdet (D+1+A) J ell B C R Kfull Tmod Sshift
    Cmod Sfreq W hell hB hKfull
  refine ⟨S₀,hS₀,?_⟩
  intro S hS
  filter_upwards [hdecay S hS,hsum,
    eventually_candidate_pattern_harmonic_decay hc hb hKdet
      (le_max_right R 0) (le_max_right C 0) J ell 0 (D+1),
    eventually_actual_rough_source_factor_properties hc hγrough,
    eventually_actual_remaining_factor_properties hc,
    eventually_ge_atTop (2 : ℝ)] with L hdec hsumL herror hfactor hremain hL
  intro rQ hrQ hj take hkeep ξ lo hi aM vM ν₀ ν₁ qM _ χM hvM hqM hν₀ hν₁
    σ qQ _ χQ hqQ hσ P mass pool α₀ α₁ β γ probes r t hrt hbig Q hQ
    U V hUlo hUhi hVlo hVhi k hk hk0 hkfull j hjd a b ha Z
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hα₀ := hfactor S aM vM (Ioc lo hi) qM χM ν₀
  have hα₁ := hfactor S aM vM (Ioc lo hi) qM χM ν₁
  have hθ (n : ℕ) : ‖typeIIPhase σ n*χQ (n : ZMod qQ)‖ ≤ 1 := by
    rw [norm_mul,typeIIPhase_norm,one_mul]
    exact χQ.norm_le_one _
  have hβγ := hremain rQ jStar hrQ hj take hkeep ξ _ hθ
  have hQ' : (Q : ℝ) ≤ L^(max R 0) :=
    hQ.trans (Real.rpow_le_rpow_of_exponent_le hL1 (le_max_left _ _))
  have hξ : L^(-(max C 0)) ≤ L^(-C) :=
    Real.rpow_le_rpow_of_exponent_le hL1 (neg_le_neg (le_max_left _ _))
  have he := herror (candidatePIndices c L) (subset_refl _) probes r t hrt Q (L^(-B)) (L^(-C))
    hQ' hξ a b pool (fun g p hp => mem_biUnion.mpr ⟨g.val,g.property,hp⟩)
    α₀ β γ α₁ β γ
    (by simpa only [Real.rpow_zero] using hα₀.1)
    (by simpa only [Real.rpow_zero] using hβγ.1)
    (by simpa only [Real.rpow_zero] using hβγ.2.2)
    (by simpa only [Real.rpow_zero] using hα₁.1)
    (by simpa only [Real.rpow_zero] using hβγ.1)
    (by simpa only [Real.rpow_zero] using hβγ.2.2)
    U V hUlo hUhi hVlo hVhi k hk j hjd
  have hc' := hsumL (candidatePIndices c L) (subset_refl _) ell probes r t hrt (D+1)
    (fun ab => ∑ aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t (.inr ab)),
      (physicalAuxMass mass (repeatedBigPrimePatternCut probes r t (.inr ab)) aux : ℂ)*
        physicalFreePositiveHarmonicMain P mass probes r t hrt Q (L^(-B)) (L^(-C)) (.inr ab) aux
          a b Z k pool α₀ β γ α₁ β γ)
    (fun ab => hdec rQ hrQ hj take hkeep ξ lo hi aM vM ν₀ ν₁ qM χM hvM hqM hν₀ hν₁
      σ qQ χQ hqQ hσ probes r t hrt hbig ab Q hQ
      U V hUlo hUhi hVlo hVhi k hk hk0 hkfull j hjd a b ha)
  calc
    _ ≤ L^(-(D+1)) + L^(-(D+1)) :=
      (norm_add_le _ _).trans (Erdos1057Adapter.rootAddLeAdd he hc')
    _ = 2*L^(-(D+1)) := by ring
    _ ≤ L*L^(-(D+1)) := mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hL0.le _)
    _ = L^(-D) := by
      nth_rw 1 [← Real.rpow_one L]
      rw [← Real.rpow_add hL0]
      congr 1
      ring
end Bounty.WeakZeroFree
namespace Bounty.WeakZeroFree
end Bounty.WeakZeroFree
end
section
open scoped Topology BigOperators Classical
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem actual_determinant_shift_power {L K : ℝ} (hL : 3 ≤ L) (hK : 0 ≤ K)
    {k : ℤ} (hk : k ∈ Icc (-(typeIIAdmissibleDeterminantBound L K : ℤ))
      (typeIIAdmissibleDeterminantBound L K : ℤ)) :
    |(k : ℝ)| ≤ L^(K+89) := by
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hk' : |(k : ℝ)| ≤ (typeIIAdmissibleDeterminantBound L K : ℝ) := by
    apply abs_le.mpr
    obtain ⟨hklo, hkhi⟩ := mem_Icc.mp hk
    constructor
    · exact_mod_cast hklo
    · exact_mod_cast hkhi
  calc
    _ ≤ 3*L^(K+88) := hk'.trans (determinant_bound_le_three_rpow_public hL1 hK)
    _ ≤ L*L^(K+88) := mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hL0.le _)
    _ = L^(K+89) := by
      calc
        L*L^(K+88) = L^(1 : ℝ)*L^(K+88) := by rw [Real.rpow_one]
        _ = L^((1 : ℝ)+(K+88)) := (Real.rpow_add hL0 _ _).symm
        _ = L^(K+89) := by congr 1; ring
end Bounty
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_D_le_exp {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hP : ∀ g p, p ∈ P g → (p : ℝ) ≤ Real.exp B)
    (C : G → Finset (Fin J)) (labels : PhysicalMarkLists P J ell)
    (aux : PhysicalAuxLabels P C) :
    (physicalD C labels aux : ℝ) ≤
      Real.exp ((Fintype.card G : ℝ) * (2 * J) * B) := by
  classical
  have hprod (S : Finset (Fin J)) (f : S → ℕ)
      (hf : ∀ i, (f i : ℝ) ≤ Real.exp B) :
      ((∏ i, f i : ℕ) : ℝ) ≤ Real.exp ((J : ℝ) * B) := by
    calc
      _ = ∏ i : S, (f i : ℝ) := by simp only [Nat.cast_prod]
      _ ≤ ∏ _i : S, Real.exp B :=
        prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => hf i)
      _ = Real.exp ((S.card : ℝ) * B) := by
        rw [← Real.exp_sum]
        simp only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ ≤ Real.exp ((J : ℝ) * B) := by
        apply Real.exp_le_exp.mpr
        apply mul_le_mul_of_nonneg_right _ hB
        exact_mod_cast (show S.card ≤ J by simpa using card_le_univ S)
  have hg (g : G) : (physicalGroupD C labels aux g : ℝ) ≤
      Real.exp ((2 * J : ℝ) * B) := by
    have hleft := hprod (univ \ C g) (fun j => (labels g (Sum.inl j.val)).val)
      (fun j => hP g _ (labels g (Sum.inl j.val)).property)
    rw [Finset.prod_coe_sort (univ \ C g) (fun j => (labels g (Sum.inl j)).val)] at hleft
    have hright := hprod (C g) (fun j => (aux g j).val)
      (fun j => hP g _ (aux g j).property)
    calc
      _ ≤ Real.exp ((J : ℝ)*B) * Real.exp ((J : ℝ)*B) := by
        unfold physicalGroupD
        rw [Nat.cast_mul]
        exact mul_le_mul hleft hright (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  calc
    _ = ∏ g, (physicalGroupD C labels aux g : ℝ) := by
      simp only [physicalD, Nat.cast_prod]
    _ ≤ ∏ _g : G, Real.exp ((2 * J : ℝ) * B) :=
      prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun g _ => hg g)
    _ = _ := by
      rw [← Real.exp_sum]
      simp only [sum_const, card_univ, nsmul_eq_mul]
      congr 1
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_D_max_le_exp {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} {B : ℝ} (hB : 0 ≤ B)
    (hP : ∀ g p, p ∈ P g → (p : ℝ) ≤ Real.exp B)
    (C : G → Finset (Fin J)) :
    (physicalDMax P J ell C : ℝ) ≤
      Real.exp ((Fintype.card G : ℝ) * (2 * J) * B) := by
  classical
  rw [physicalDMax, ← Nat.le_floor_iff (Real.exp_pos _).le]
  apply Finset.sup_le
  intro a _
  exact Nat.le_floor (physical_D_le_exp hB hP C a.1 a.2)
end Bounty
open Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_scaled_log_power {A s t ε : ℝ}
    (hA : 0 ≤ A) (hst : s < t) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, A*L^s*Real.log L ≤ ε*L^t := by
  have hsmall := ((isLittleO_log_rpow_atTop (sub_pos.mpr hst)).const_mul_left A).bound hε
  filter_upwards [hsmall, eventually_ge_atTop (1 : ℝ)] with L hb hL
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hn : A*Real.log L ≤ ε*L^(t-s) := by
    simpa only [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hA (Real.log_nonneg hL)),
      abs_of_nonneg (Real.rpow_nonneg hL0.le (t-s))] using hb
  calc
    _ = L^s*(A*Real.log L) := by ring
    _ ≤ L^s*(ε*L^(t-s)) :=
      mul_le_mul_of_nonneg_left hn (Real.rpow_nonneg hL0.le s)
    _ = ε*(L^s*L^(t-s)) := by ring
    _ = ε*L^t := by rw [← Real.rpow_add hL0]; congr 2; ring
end Bounty
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_D_max_le_exp_power {c ε t : ℝ}
    (hc : 0 < c) (hε : 0 < ε) (ht : (2/5 : ℝ) < t) (J : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (S : Finset ℕ), S ⊆ candidatePIndices c L →
      ∀ (ell : ℕ) (C : S → Finset (Fin J)),
      (physicalDMax (fun g : S => candidatePBand (c*L) g.val) J ell C : ℝ) ≤
        Real.exp (ε*L^t) := by
  obtain ⟨v, W, _, _, hpool⟩ := exists_candidate_P_pool_bounds hc
  let D : ℝ := (2 * J) * (2/(5*Real.log 2))
  filter_upwards [hpool, eventually_scaled_log_power
    (A := D) (by dsimp [D]; positivity) (s := (2/5 : ℝ)) ht hε]
    with L hp hscaled
  intro S hS ell C
  have hL : 0 ≤ L := zero_le_one.trans hp.1
  have hScard : (S.card : ℝ) ≤ (2/(5*Real.log 2))*Real.log L :=
    (Nat.cast_le.mpr (card_le_card hS)).trans hp.2.2.2.1
  have hlabels (g : S) (p : ℕ) (hpm : p ∈ candidatePBand (c*L) g.val) :
      (p : ℝ) ≤ Real.exp (L^(2/5 : ℝ)) :=
    ((hp.2.2.2.2.2 g.val (hS g.property)).2.2 p hpm).2.2
  calc
    _ ≤ Real.exp ((S.card : ℝ) * (2 * J) * L^(2/5 : ℝ)) := by
      simpa only [Fintype.card_coe] using physical_D_max_le_exp
        (J := J) (ell := ell) (Real.rpow_nonneg (zero_le_one.trans hp.1) _) hlabels C
    _ ≤ Real.exp (D * L^(2/5 : ℝ) * Real.log L) := by
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_right hScard
        (show 0 ≤ (2 * J : ℝ) * L^(2/5 : ℝ) by positivity)
      dsimp [D]
      nlinarith
    _ ≤ _ := Real.exp_le_exp.mpr hscaled
end Bounty
open Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_rpow_le_exp_power (K : ℝ) {t ε : ℝ}
    (ht : 0 < t) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, L^K ≤ Real.exp (ε*L^t) := by
  filter_upwards [eventually_scaled_log_power (A := max K 0)
    (le_max_right _ _) (s := 0) ht hε,
    eventually_ge_atTop (1 : ℝ)] with L hscale hL
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  simp only [Real.rpow_zero, mul_one] at hscale
  rw [Real.rpow_def_of_pos hL0]
  apply Real.exp_le_exp.mpr
  calc
    Real.log L*K = K*Real.log L := mul_comm _ _
    _ ≤ max K 0*Real.log L :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.log_nonneg hL)
    _ ≤ ε*L^t := hscale
end Bounty
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_positive_step_power {c t ε : ℝ}
    (hc : 0 < c) (ht : (2/5 : ℝ) < t) (hε : 0 < ε) (J : ℕ) (K : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (S : Finset ℕ), S ⊆ candidatePIndices c L →
      ∀ (ell : ℕ) {I : Type} (patterns : Finset I)
        (C : I → S → Finset (Fin J)) (k : I → ℤ),
        (∀ i ∈ patterns, |(k i : ℝ)| ≤ L^K) →
          ((max 1 (physicalOperatorStepBound
            (fun g : S => candidatePBand (c*L) g.val) J ell patterns C k) : ℕ) : ℝ)
            ≤ Real.exp (ε*L^t) := by
  have hε2 : 0 < ε/2 := by positivity
  have ht0 : 0 < t := by linarith
  filter_upwards [eventually_candidate_D_max_le_exp_power hc hε2 ht J,
    eventually_rpow_le_exp_power K ht0 hε2,
    eventually_ge_atTop (1 : ℝ)] with L hD hpoly hL
  intro S hS ell I patterns C k hk
  have hL0 : 0 ≤ L := zero_le_one.trans hL
  rw [Nat.cast_max, Nat.cast_one]
  apply max_le
  · exact Real.one_le_exp_iff.mpr (mul_nonneg hε.le (Real.rpow_nonneg hL0 _))
  · rw [← Nat.le_floor_iff (Real.exp_pos _).le]
    apply Finset.sup_le
    intro i hi
    apply Nat.le_floor
    unfold physicalStepBound
    rw [Nat.cast_mul, Nat.cast_natAbs, Int.cast_abs]
    calc
      _ ≤ Real.exp (ε/2*L^t) * Real.exp (ε/2*L^t) :=
        mul_le_mul ((hk i hi).trans hpoly) (hD S hS ell (C i))
          (Nat.cast_nonneg _) (Real.exp_pos _).le
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
end Bounty
open Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_polynomial_sqrt_radius (M : ℝ) {b : ℝ} (hb : 0 < b) :
    ∀ᶠ L : ℝ in atTop,
      L^M * Real.exp (Real.sqrt L) ≤ Real.exp (b*L)/8 := by
  filter_upwards [eventually_exp_neg_rpow_mul_rpow_mul_exp_sqrt_le
    (b := (1 : ℝ)) (by norm_num) hb (show (0 : ℝ) ≤ 1 by norm_num) M 1,
    eventually_ge_atTop (8 : ℝ)] with L hd hL
  simp only [Real.rpow_one, one_mul, Real.rpow_neg_one] at hd
  have hinv : L⁻¹ ≤ (8 : ℝ)⁻¹ := inv_anti₀ (by norm_num) hL
  have hdiv : (L^M * Real.exp (Real.sqrt L)) / Real.exp (b*L) ≤ (8 : ℝ)⁻¹ := by
    simpa only [neg_mul, mul_neg, Real.exp_neg, div_eq_mul_inv, mul_assoc, mul_comm, mul_left_comm]
      using hd.trans hinv
  have h := (div_le_iff₀ (Real.exp_pos (b*L))).mp hdiv
  simpa only [div_eq_mul_inv, mul_comm] using h
end Bounty
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_positive_graph_radius {c b : ℝ}
    (hc : 0 < c) (hb : 0 < b) (J : ℕ) (K M : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (S : Finset ℕ), S ⊆ candidatePIndices c L →
      ∀ (ell : ℕ) {I : Type} (patterns : Finset I)
        (C : I → S → Finset (Fin J)) (k : I → ℤ),
        (∀ i ∈ patterns, |(k i : ℝ)| ≤ L^K) →
        ∀ N : ℕ, (N : ℝ) ≤ L^M →
          ((N * max 1 (physicalOperatorStepBound
            (fun g : S => candidatePBand (c*L) g.val) J ell patterns C k) : ℕ) : ℝ)
            ≤ Real.exp (b*L)/8 := by
  filter_upwards [eventually_candidate_positive_step_power hc
    (t := (1/2 : ℝ)) (by norm_num) (show (0 : ℝ) < 1 by norm_num) J K,
    eventually_polynomial_sqrt_radius M hb,
    eventually_ge_atTop (1 : ℝ)] with L hs hr hL
  intro S hS ell I patterns C k hk N hN
  have hstep := hs S hS ell patterns C k hk
  rw [one_mul, ← Real.sqrt_eq_rpow] at hstep
  calc
    _ ≤ L^M * Real.exp (Real.sqrt L) := by
      rw [Nat.cast_mul]
      exact mul_le_mul hN hstep (Nat.cast_nonneg _)
        (Real.rpow_nonneg (zero_le_one.trans hL) _)
    _ ≤ _ := hr
end Bounty
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_positive_dyadic_radius {c b : ℝ}
    (hc : 0 < c) (hb : 0 < b) (J : ℕ) (K : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (S : Finset ℕ), S ⊆ candidatePIndices c L →
      ∀ (ell : ℕ) {I : Type} (patterns : Finset I)
        (C : I → S → Finset (Fin J)) (k : I → ℤ),
        (∀ i ∈ patterns, |(k i : ℝ)| ≤ L^K) →
        ∀ Z : ℝ, Real.exp (b*L) ≤ Z →
          (((2 * ⌈L^(13/25 : ℝ)⌉₊) * max 1 (physicalOperatorStepBound
            (fun g : S => candidatePBand (c*L) g.val) J ell patterns C k) : ℕ) : ℝ)
            ≤ Z/8 := by
  filter_upwards [eventually_candidate_positive_graph_radius hc hb J K 1,
    eventually_repeated_big_visit_density_le (alpha := (13/25 : ℝ))
      (tau := 1) (by norm_num) (by norm_num)] with L hradius hlength
  intro S hS ell I patterns C k hk Z hZ
  have hN : (((2 * ⌈L^(13/25 : ℝ)⌉₊ : ℕ) : ℝ)) ≤ L^((1 : ℝ)) := by
    apply hlength
    push_cast
    linarith
  exact (hradius S hS ell patterns C k hk _ hN).trans
    (div_le_div_of_nonneg_right hZ (by norm_num))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_raw_moment_at_least_two :
    ∀ᶠ L : ℝ in atTop, 2 ≤ ⌈L^(13/25 : ℝ)⌉₊ := by
  filter_upwards [(tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 13/25)).eventually_ge_atTop 2]
    with L hL
  exact_mod_cast hL.trans (Nat.le_ceil (L^(13/25 : ℝ)))
end Bounty
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem positive_invariant_endpoint_shared_scale_of_pool
    {G : Type*} [Fintype G] [DecidableEq G] {P : G → Finset ℕ} {J ell : ℕ}
    (C : G → Finset (Fin J)) (hprime : ∀ g p, p ∈ P g → p.Prime)
    (pool : Finset ℕ) (hpool : ∀ g, P g ⊆ pool)
    (α β γ : ℕ → ℂ) (L : PhysicalMarkLists P J ell) (w : ℤ) :
    positiveInvariantEndpoint pool α β γ ((physicalSharedFactor C L : ℤ) * w) =
      positiveInvariantEndpoint pool α β γ w := by
  have hs : 0 < (physicalSharedFactor C L : ℤ) := by
    exact_mod_cast physical_shared_factor_pos C L hprime
  have hm : physicalSharedFactor C L ∈ Nat.factoredNumbers pool :=
    Nat.factoredNumbers_mono (by
      intro p hp
      obtain ⟨g, _, hp⟩ := mem_biUnion.mp hp
      exact hpool g hp) (physical_shared_factor_supported C L hprime)
  have he : invariantTripleEndpoint pool α β γ
      ((physicalSharedFactor C L : ℤ) * w).natAbs =
      invariantTripleEndpoint pool α β γ w.natAbs := by
    simpa only [Int.natAbs_mul, Int.natAbs_natCast] using
      invariant_triple_endpoint_mul_supported hm α β γ w.natAbs
  simp only [positiveInvariantEndpoint, mul_pos_iff_of_pos_left hs, he]
end Bounty
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_prime_positive_harmonic_root_of_pool
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ) (probes : G → Finset (Fin J))
    (r t : Finset G) (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ)
    (i : RepeatedBigPrimePatternIndex (ell := ell) probes r t)
    (aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t i))
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (hprime : ∀ g p, p ∈ P g → p.Prime)
    (pool : Finset ℕ) (hpool : ∀ g, P g ⊆ pool)
    (q a b : ℝ) (k : ℤ) (positions : Finset ℤ)
    (α₀ β₀ γ₀ α₁ β₁ γ₁ : ℕ → ℂ) {Z : ℝ} (hZ : 0 < Z)
    (hclosure : physicalFixedAuxPositionClosure P
      (repeatedBigPrimePatternCut probes r t i) ell k aux
      (harmonicPositiveSupport Z k (physicalFreeFactor (repeatedBigPrimePatternCut probes r t i) aux)) ⊆ positions) :
    physicalFixedRootCorrelation V (repeatedBigPrimePatternCut probes r t i) q (-(a+b)) k
      (physicalRootPrimeKernel P V probes r t hrt Q h ξ i) aux positions
      (fun n => physicalPhase (-a) n.natAbs *
        positiveInvariantEndpoint pool α₀ β₀ γ₀ n)
      (fun n => physicalPhase b n.natAbs *
        positiveInvariantEndpoint pool α₁ β₁ γ₁ n)
      (fun x => (typeIIHarmonicDyadic x : ℂ)) Z =
    (physicalAuxMass V (repeatedBigPrimePatternCut probes r t i) aux : ℂ) *
      ∑ w ∈ harmonicPositiveSupport Z k (physicalFreeFactor (repeatedBigPrimePatternCut probes r t i) aux),
        ((typeIIHarmonicDyadic ((w : ℝ) /
          (Z * physicalFreeFactor (repeatedBigPrimePatternCut probes r t i) aux)) : ℂ) *
          (w : ℂ)⁻¹ *
          (starRingEnd ℂ) (invariantTripleEndpoint pool α₀ β₀ γ₀ w.natAbs) *
          invariantTripleEndpoint pool α₁ β₁ γ₁
            (w + k * (physicalFreeFactor (repeatedBigPrimePatternCut probes r t i) aux : ℕ)).natAbs) *
        physicalFullPairCorrelation P (repeatedBigPrimePatternCut probes r t i) V q w.natAbs
          (w + k * (physicalFreeFactor (repeatedBigPrimePatternCut probes r t i) aux : ℕ)).natAbs
          (physicalOriginalPrimePairCoefficient P V probes r t hrt Q h ξ i aux a b w.natAbs
            (w + k * (physicalFreeFactor (repeatedBigPrimePatternCut probes r t i) aux : ℕ)).natAbs) := by
  have hd : 0 < physicalFreeFactor (repeatedBigPrimePatternCut probes r t i) aux :=
    prod_pos (fun g _ => prod_pos (fun j _ => (hprime g _ (aux g j).property).pos))
  have hbase := physical_fixed_root_full_pair_on_fixed_support hdis hprime V
    (repeatedBigPrimePatternCut probes r t i) q a b k
    (physicalRootPrimeKernel P V probes r t hrt Q h ξ i) aux positions
    (harmonicPositiveSupport Z k (physicalFreeFactor (repeatedBigPrimePatternCut probes r t i) aux)) hclosure
    (positiveInvariantEndpoint pool α₀ β₀ γ₀) (positiveInvariantEndpoint pool α₁ β₁ γ₁)
    (fun x => (typeIIHarmonicDyadic x : ℂ)) Z
    (positive_invariant_endpoint_shared_scale_of_pool _ hprime pool hpool α₀ β₀ γ₀)
    (positive_invariant_endpoint_shared_scale_of_pool _ hprime pool hpool α₁ β₁ γ₁)
    (original_harmonic_test_support pool α₀ β₀ γ₀ α₁ β₁ γ₁ hZ k hd)
  apply Eq.trans hbase
  congr 1
  apply sum_congr rfl
  intro w hw
  have hs := mem_harmonic_positive_support hw
  rw [positiveInvariantEndpoint, if_pos hs.1,
    positiveInvariantEndpoint, if_pos hs.2.2.2]
  rfl
end Bounty
open Finset
open scoped Classical
namespace Bounty
section
variable {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ) (probes : G → Finset (Fin J))
    (r t : Finset G) (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ)
    (a b Z : ℝ) (k : ℤ) (pool : Finset ℕ) (α β γ α' β' γ' : ℕ → ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSignedPositiveHarmonicResidual : ℂ :=
  ∑ i : RepeatedBigPrimePatternIndex (ell := ell) probes r t,
    ∑ aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t i),
      let cut := repeatedBigPrimePatternCut probes r t i
      let d := physicalFreeFactor cut aux
      let δ : ℤ := k*(d : ℤ)
      (physicalAuxMass V cut aux : ℂ) *
        ∑ n ∈ harmonicPositiveSupport Z k d,
          ((typeIIHarmonicDyadic ((n : ℝ)/(Z*(d : ℝ))) : ℂ)/(n : ℂ)) *
            star (invariantTripleEndpoint pool α β γ n.natAbs) *
            invariantTripleEndpoint pool α' β' γ' (n+δ).natAbs *
            physicalFullPairCorrelation P cut V (1/2) n.natAbs (n+δ).natAbs
              (physicalOriginalPrimePairCoefficient P V probes r t hrt Q h ξ i aux a b
                n.natAbs (n+δ).natAbs)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_harmonic_residual_decomposition :
    physicalSignedPositiveHarmonicResidual (ell := ell) P V probes r t hrt Q h ξ a b Z k pool α β γ α' β' γ' =
      (∑ aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut (ell := ell) probes r t (.inl ())),
        (physicalAuxMass V (repeatedBigPrimePatternCut (ell := ell) probes r t (.inl ())) aux : ℂ) *
          physicalFreePositiveHarmonicMain P V probes r t hrt Q h ξ (.inl ()) aux a b Z k pool α β γ α' β' γ') +
      (∑ ab : RepeatedBigPrimePatternPair (ell := ell) probes r t,
      ∑ aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut (ell := ell) probes r t (.inr ab)),
        (physicalAuxMass V (repeatedBigPrimePatternCut (ell := ell) probes r t (.inr ab)) aux : ℂ) *
          physicalFreePositiveHarmonicMain P V probes r t hrt Q h ξ (.inr ab) aux a b Z k pool α β γ α' β' γ') +
      (∑ i : RepeatedBigPrimePatternIndex (ell := ell) probes r t,
      ∑ aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut (ell := ell) probes r t i),
        (physicalAuxMass V (repeatedBigPrimePatternCut (ell := ell) probes r t i) aux : ℂ) *
          physicalPositiveHarmonicDifference P V probes r t hrt Q h ξ i aux a b Z k pool α β γ α' β' γ') := by
  unfold physicalSignedPositiveHarmonicResidual
  calc
    _ = (∑ i : RepeatedBigPrimePatternIndex (ell := ell) probes r t,
      ∑ aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut (ell := ell) probes r t i),
        (physicalAuxMass V (repeatedBigPrimePatternCut (ell := ell) probes r t i) aux : ℂ) *
          physicalFreePositiveHarmonicMain P V probes r t hrt Q h ξ i aux a b Z k pool α β γ α' β' γ') + (∑ i : RepeatedBigPrimePatternIndex (ell := ell) probes r t,
      ∑ aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut (ell := ell) probes r t i),
        (physicalAuxMass V (repeatedBigPrimePatternCut (ell := ell) probes r t i) aux : ℂ) *
          physicalPositiveHarmonicDifference P V probes r t hrt Q h ξ i aux a b Z k pool α β γ α' β' γ') := by
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      rw [← sum_add_distrib]
      apply sum_congr rfl
      intro aux _
      rw [physical_positive_harmonic_difference_eq_main]
      dsimp only
      ring
    _ = _ := by
      congr 1
      rw [Fintype.sum_sum_type]
      simp only [Fintype.sum_unique]
end
end Bounty
open Finset
open scoped Classical
namespace Bounty
section
variable {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ) (probes : G → Finset (Fin J))
    (r t : Finset G) (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ)
    (a b Z : ℝ) (k : ℤ) (pool : Finset ℕ) (α β γ α' β' γ' : ℕ → ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSignedHarmonicPositions : Finset ℤ :=
  univ.biUnion (fun i : RepeatedBigPrimePatternIndex (ell := ell) probes r t =>
    univ.biUnion (fun aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t i) =>
      physicalFixedAuxPositionClosure P (repeatedBigPrimePatternCut probes r t i) ell k aux
        (harmonicPositiveSupport Z k (physicalFreeFactor (repeatedBigPrimePatternCut probes r t i) aux))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_signed_harmonic_position_coverage
    (i : RepeatedBigPrimePatternIndex (ell := ell) probes r t)
    (aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t i)) :
    physicalFixedAuxPositionClosure P (repeatedBigPrimePatternCut probes r t i) ell k aux
      (harmonicPositiveSupport Z k (physicalFreeFactor (repeatedBigPrimePatternCut probes r t i) aux)) ⊆
      physicalSignedHarmonicPositions (ell := ell) P probes r t Z k := by
  intro n hn
  exact mem_biUnion.mpr ⟨i, mem_univ _, mem_biUnion.mpr ⟨aux, mem_univ _, hn⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_signed_harmonic_residual_eq_root
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (hprime : ∀ g p, p ∈ P g → p.Prime) (hpool : ∀ g, P g ⊆ pool) (hZ : 0 < Z)
    (positions : Finset ℤ)
    (hclosure : physicalSignedHarmonicPositions (ell := ell) P probes r t Z k ⊆ positions) :
    physicalSignedPositiveHarmonicResidual (ell := ell) P V probes r t hrt Q h ξ a b Z k pool α β γ α' β' γ' =
      physicalMellinRootCorrelation V (univ : Finset (RepeatedBigPrimePatternIndex (ell := ell) probes r t))
        (repeatedBigPrimePatternCut probes r t) (1/2) (fun _ => -(a+b)) (fun _ => k)
        (physicalRootPrimeKernel P V probes r t hrt Q h ξ) positions
        (fun n => physicalPhase (-a) n.natAbs * positiveInvariantEndpoint pool α β γ n)
        (fun n => physicalPhase b n.natAbs * positiveInvariantEndpoint pool α' β' γ' n)
        (fun x => (typeIIHarmonicDyadic x : ℂ)) Z := by
  rw [physical_mellin_root_sum_fixed]
  unfold physicalSignedPositiveHarmonicResidual
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro aux _
  rw [physical_prime_positive_harmonic_root_of_pool P V probes r t hrt Q h ξ i aux
    hdis hprime pool hpool (1/2) a b k positions α β γ α' β' γ' hZ
    ((physical_signed_harmonic_position_coverage P probes r t Z k i aux).trans hclosure)]
  simp only [div_eq_mul_inv, starRingEnd_apply]
end
end Bounty
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_fixed_aux_closure_lower
    {G : Type*} [Fintype G] [DecidableEq G] {P : G → Finset ℕ} {J ell : ℕ}
    (C : G → Finset (Fin J)) (aux : PhysicalAuxLabels P C)
    (hprime : ∀ g p, p ∈ P g → p.Prime) {Z : ℝ} (hZ : 0 < Z) (k : ℤ)
    (hk : |(k : ℝ)| ≤ Z/4) {n : ℤ}
    (hn : n ∈ physicalFixedAuxPositionClosure P C ell k aux
      (harmonicPositiveSupport Z k (physicalFreeFactor C aux))) : Z/4 < (n : ℝ) := by
  obtain ⟨L, _, hn⟩ := mem_biUnion.mp hn
  have hs : (1 : ℝ) ≤ physicalSharedFactor C L := by
    exact_mod_cast physical_shared_factor_pos C L hprime
  have hdN : 0 < physicalFreeFactor C aux :=
    prod_pos (fun g _ => prod_pos (fun j _ => (hprime g _ (aux g j).property).pos))
  have hd : (1 : ℝ) ≤ physicalFreeFactor C aux := by exact_mod_cast hdN
  have hmul (x : ℝ) (hx : Z/4 < x) : Z/4 < (physicalSharedFactor C L : ℝ)*x := by
    have hx0 : 0 ≤ x := le_of_lt ((by positivity : 0 < Z/4).trans hx)
    nlinarith [mul_nonneg (sub_nonneg.mpr hs) hx0]
  rcases mem_union.mp hn with hn | hn
  · obtain ⟨w, hw, rfl⟩ := mem_image.mp hn
    have hw' := mem_harmonic_positive_support hw
    push_cast
    apply hmul
    nlinarith [mul_nonneg hZ.le (sub_nonneg.mpr hd)]
  · obtain ⟨w, hw, rfl⟩ := mem_image.mp hn
    have hw' := mem_harmonic_positive_support hw
    have hklo := (abs_le.mp hk).1
    have hkm := mul_le_mul_of_nonneg_right hklo (Nat.cast_nonneg (physicalFreeFactor C aux))
    push_cast
    apply hmul
    nlinarith [mul_nonneg hZ.le (sub_nonneg.mpr hd)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_signed_harmonic_positions_lower
    {G : Type*} [Fintype G] [DecidableEq G] {P : G → Finset ℕ} {J ell : ℕ}
    (probes : G → Finset (Fin J)) (r t : Finset G)
    (hprime : ∀ g p, p ∈ P g → p.Prime) {Z : ℝ} (hZ : 0 < Z) (k : ℤ)
    (hk : |(k : ℝ)| ≤ Z/4) {n : ℤ}
    (hn : n ∈ physicalSignedHarmonicPositions (ell := ell) P probes r t Z k) :
    Z/4 < (n : ℝ) := by
  obtain ⟨i, _, hn⟩ := mem_biUnion.mp hn
  obtain ⟨aux, _, hn⟩ := mem_biUnion.mp hn
  exact physical_fixed_aux_closure_lower (ell := ell)
    (repeatedBigPrimePatternCut probes r t i) aux hprime hZ k hk hn
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_signed_harmonic_dyadic_lower
    {G : Type*} [Fintype G] [DecidableEq G] {P : G → Finset ℕ} {J ell : ℕ}
    (probes : G → Finset (Fin J)) (r t : Finset G)
    (hprime : ∀ g p, p ∈ P g → p.Prime) {Z : ℝ} (hZ : 0 < Z) (k : ℤ)
    (hk : |(k : ℝ)| ≤ Z/4) {j : ℕ}
    (hj : j ∈ (physicalSignedHarmonicPositions (ell := ell) P probes r t Z k).image
      (fun n => n.natAbs.log2)) : Z/8 < (2 : ℝ)^j := by
  obtain ⟨n, hn, hj⟩ := mem_image.mp hj
  have hl := physical_signed_harmonic_positions_lower probes r t hprime hZ k hk hn
  have hn0 : 0 < n := by exact_mod_cast ((by positivity : (0 : ℝ) < Z/4).trans hl)
  have hb := (Nat.log2_eq_iff (Int.natAbs_ne_zero.mpr (ne_of_gt hn0))).mp hj
  have he : (n.natAbs : ℤ) = n := by rw [Int.natCast_natAbs, abs_of_pos hn0]
  have he' : (n.natAbs : ℝ) = n := by
    calc
      (n.natAbs : ℝ) = ((n.natAbs : ℤ) : ℝ) := by simp
      _ = (n : ℝ) := congrArg (fun z : ℤ => (z : ℝ)) he
  have hb' : (n.natAbs : ℝ) < (2 : ℝ)^(j+1) := by exact_mod_cast hb.2
  rw [he', pow_succ] at hb'
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_signed_harmonic_dyadic_radius
    {G : Type*} [Fintype G] [DecidableEq G] {P : G → Finset ℕ} {J ell : ℕ}
    (probes : G → Finset (Fin J)) (r t : Finset G)
    (hprime : ∀ g p, p ∈ P g → p.Prime) {Z : ℝ} (hZ : 0 < Z) (k : ℤ)
    (hk : |(k : ℝ)| ≤ Z/4) {j radius : ℕ} (hr : (radius : ℝ) ≤ Z/8)
    (hj : j ∈ (physicalSignedHarmonicPositions (ell := ell) P probes r t Z k).image
      (fun n => n.natAbs.log2)) : radius ≤ 2^j := by
  exact_mod_cast (hr.trans_lt (physical_signed_harmonic_dyadic_lower probes r t hprime hZ k hk hj)).le
end Bounty
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_fixed_aux_closure_upper
    {G : Type*} [Fintype G] [DecidableEq G] {P : G → Finset ℕ} {J ell : ℕ}
    (C : G → Finset (Fin J)) (aux : PhysicalAuxLabels P C)
    {Z : ℝ} (hZ : 0 ≤ Z) (k : ℤ) (hk : |(k : ℝ)| ≤ Z) {n : ℤ}
    (hn : n ∈ physicalFixedAuxPositionClosure P C ell k aux
      (harmonicPositiveSupport Z k (physicalFreeFactor C aux))) :
    (n : ℝ) ≤ 3*Z*(physicalDMax P J ell C : ℝ) := by
  obtain ⟨L, _, hn⟩ := mem_biUnion.mp hn
  have hmax : (physicalD C L aux : ℝ) ≤ physicalDMax P J ell C :=
    Nat.cast_le.mpr (physical_D_le_max P J ell C L aux)
  have htop : 3*Z*(physicalD C L aux : ℝ) ≤ 3*Z*(physicalDMax P J ell C : ℝ) :=
    mul_le_mul_of_nonneg_left hmax (by positivity)
  rw [physical_D_shared_free, Nat.cast_mul] at htop
  have hs : (0 : ℝ) ≤ physicalSharedFactor C L := Nat.cast_nonneg _
  have hd : (0 : ℝ) ≤ physicalFreeFactor C aux := Nat.cast_nonneg _
  rcases mem_union.mp hn with hn | hn
  · obtain ⟨w, hw, rfl⟩ := mem_image.mp hn
    have hw' := (mem_harmonic_positive_support hw).2.2.1
    push_cast
    calc
      _ ≤ (physicalSharedFactor C L : ℝ)*(2*Z*(physicalFreeFactor C aux : ℝ)) :=
        mul_le_mul_of_nonneg_left hw' hs
      _ ≤ 3*Z*((physicalSharedFactor C L : ℝ)*(physicalFreeFactor C aux : ℝ)) := by
        nlinarith [mul_nonneg hZ (mul_nonneg hs hd)]
      _ ≤ _ := htop
  · obtain ⟨w, hw, rfl⟩ := mem_image.mp hn
    have hw' := (mem_harmonic_positive_support hw).2.2.1
    have hk' := mul_le_mul_of_nonneg_right ((le_abs_self (k : ℝ)).trans hk) hd
    push_cast
    calc
      _ ≤ (physicalSharedFactor C L : ℝ)*(3*Z*(physicalFreeFactor C aux : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ hs
        linarith
      _ = 3*Z*((physicalSharedFactor C L : ℝ)*(physicalFreeFactor C aux : ℝ)) := by ring
      _ ≤ _ := htop
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_signed_harmonic_positions_upper
    {G : Type*} [Fintype G] [DecidableEq G] {P : G → Finset ℕ} {J ell : ℕ}
    (probes : G → Finset (Fin J)) (r t : Finset G)
    {Z H : ℝ} (hZ : 0 ≤ Z) (k : ℤ) (hk : |(k : ℝ)| ≤ Z)
    (hD : ∀ i : RepeatedBigPrimePatternIndex (ell := ell) probes r t,
      (physicalDMax P J ell (repeatedBigPrimePatternCut probes r t i) : ℝ) ≤ H)
    {n : ℤ} (hn : n ∈ physicalSignedHarmonicPositions (ell := ell) P probes r t Z k) :
    (n : ℝ) ≤ 3*Z*H := by
  obtain ⟨i, _, hn⟩ := mem_biUnion.mp hn
  obtain ⟨aux, _, hn⟩ := mem_biUnion.mp hn
  exact (physical_fixed_aux_closure_upper (repeatedBigPrimePatternCut probes r t i)
    aux hZ k hk hn).trans (mul_le_mul_of_nonneg_left (hD i) (by positivity))
end Bounty
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_D_max_le_exp {c ε : ℝ}
    (hc : 0 < c) (hε : 0 < ε) (J : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (S : Finset ℕ), S ⊆ candidatePIndices c L →
      ∀ (ell : ℕ) (C : S → Finset (Fin J)),
      (physicalDMax (fun g : S => candidatePBand (c*L) g.val) J ell C : ℝ) ≤
        Real.exp (ε*L) := by
  obtain ⟨v, W, _, _, hpool⟩ := exists_candidate_P_pool_bounds hc
  let D : ℝ := (2 * J) * (2/(5*Real.log 2))
  filter_upwards [hpool, eventually_scaled_log_sublinear
    (A := D) (by dsimp [D]; positivity) (s := (2/5 : ℝ)) (by norm_num) hε]
    with L hp hscaled
  intro S hS ell C
  have hL : 0 ≤ L := zero_le_one.trans hp.1
  have hScard : (S.card : ℝ) ≤ (2/(5*Real.log 2))*Real.log L :=
    (Nat.cast_le.mpr (card_le_card hS)).trans hp.2.2.2.1
  have hlabels (g : S) (p : ℕ) (hpm : p ∈ candidatePBand (c*L) g.val) :
      (p : ℝ) ≤ Real.exp (L^(2/5 : ℝ)) :=
    ((hp.2.2.2.2.2 g.val (hS g.property)).2.2 p hpm).2.2
  calc
    _ ≤ Real.exp ((S.card : ℝ) * (2 * J) * L^(2/5 : ℝ)) := by
      simpa only [Fintype.card_coe] using physical_D_max_le_exp
        (J := J) (ell := ell) (Real.rpow_nonneg (zero_le_one.trans hp.1) _) hlabels C
    _ ≤ Real.exp (D * L^(2/5 : ℝ) * Real.log L) := by
      apply Real.exp_le_exp.mpr
      have hh := mul_le_mul_of_nonneg_right hScard
        (show 0 ≤ (2 * J : ℝ) * L^(2/5 : ℝ) by positivity)
      dsimp [D]
      nlinarith
    _ ≤ _ := Real.exp_le_exp.mpr hscaled
end Bounty
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_harmonic_positions_upper {c : ℝ} (hc : 0 < c)
    (J : ℕ) (a : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (S : Finset ℕ), S ⊆ candidatePIndices c L →
      ∀ (ell : ℕ) (probes : S → Finset (Fin J)) (r t : Finset S)
        (Z : ℝ) (k : ℤ), 0 ≤ Z → Z ≤ Real.exp (a*L) → |(k : ℝ)| ≤ Z →
        ∀ n ∈ physicalSignedHarmonicPositions (ell := ell)
          (fun g : S => candidatePBand (c*L) g.val) probes r t Z k,
          (n : ℝ) ≤ Real.exp ((a+2)*L) := by
  filter_upwards [eventually_candidate_D_max_le_exp hc
    (show (0 : ℝ) < 1 by norm_num) J,
    eventually_ge_atTop (Real.log (3 : ℝ))] with L hd hL
  intro S hS ell probes r t Z k hZ hZhi hk n hn
  have h3 : (3 : ℝ) ≤ Real.exp L := by
    rw [← Real.exp_log (by norm_num : (0 : ℝ) < 3)]
    exact Real.exp_le_exp.mpr hL
  have hbound := physical_signed_harmonic_positions_upper probes r t hZ k hk
    (fun i => hd S hS ell (repeatedBigPrimePatternCut probes r t i)) hn
  rw [one_mul] at hbound
  calc
    (n : ℝ) ≤ 3*Z*Real.exp L := hbound
    _ ≤ Real.exp L * Real.exp (a*L) * Real.exp L := by gcongr
    _ = Real.exp ((a+2)*L) := by
      rw [← Real.exp_add, ← Real.exp_add]
      congr 1
      ring
end Bounty
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_actual_harmonic_positions_bounds {c b K : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hK : 0 ≤ K) (J : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (S : Finset ℕ), S ⊆ candidatePIndices c L →
      ∀ (ell : ℕ) (probes : S → Finset (Fin J)) (r t : Finset S),
      ∀ U V : ℝ, Real.exp (b*L) ≤ U → U ≤ Real.exp L →
        Real.exp (b*L) ≤ V → V ≤ Real.exp L →
      ∀ k ∈ Icc (-(typeIIAdmissibleDeterminantBound L K : ℤ))
        (typeIIAdmissibleDeterminantBound L K : ℤ),
      ∀ j ∈ range (typeIISmoothDyadicCount L),
      ∀ n ∈ physicalSignedHarmonicPositions (ell := ell)
        (fun g : S => candidatePBand (c*L) g.val) probes r t
        (typeIISmoothDyadicScale U V (U*L^(-K)) j) k,
        0 < n ∧ (n : ℝ) ≤ Real.exp (6*L) := by
  filter_upwards [eventually_candidate_harmonic_positions_upper hc J 4,
    eventually_actual_harmonic_scale_inputs hb hK,
    eventually_typeII_original_harmonic_shift_small hb hK] with L hupper hscale hshift
  intro S hS ell probes r t U V hUlo hUhi hVlo hVhi k hk j hj n hn
  obtain ⟨hZ, _, hkZ, hZhi⟩ := hscale U V hUlo hUhi hVlo hVhi k hk j hj
  have hkquarter := hshift U V hUlo hUhi hVlo hVhi k hk j hj
  have hprime (g : S) (p : ℕ) (hp : p ∈ candidatePBand (c*L) g.val) : p.Prime :=
    ((mem_dyadicPrimeBand_iff (c*L) (3/2) (9/5) g.val p).mp hp).1
  have hlower := physical_signed_harmonic_positions_lower probes r t hprime hZ k hkquarter hn
  refine ⟨?_, ?_⟩
  · have hpos : (0 : ℝ) < n := lt_trans (div_pos hZ (by norm_num)) hlower
    exact_mod_cast hpos
  · have hu := hupper S hS ell probes r t _ k hZ.le (by linarith) hkZ n hn
    norm_num only [show (4 : ℝ)+2=6 by norm_num] at hu
    exact hu
end Bounty
open Finset Filter
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_actual_raw_dyadic_radius {c b K : ℝ}
    (hc : 0 < c) (hb : 0 < b) (hK : 0 ≤ K) (J : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (S : Finset ℕ), S ⊆ candidatePIndices c L →
      ∀ (ell : ℕ) (probes : S → Finset (Fin J)) (r t : Finset S),
      ∀ U V : ℝ, Real.exp (b*L) ≤ U → U ≤ Real.exp L →
        Real.exp (b*L) ≤ V → V ≤ Real.exp L →
      ∀ k ∈ Icc (-(typeIIAdmissibleDeterminantBound L K : ℤ))
        (typeIIAdmissibleDeterminantBound L K : ℤ),
      ∀ j ∈ range (typeIISmoothDyadicCount L),
      let P := fun g : S => candidatePBand (c*L) g.val
      let Z := typeIISmoothDyadicScale U V (U*L^(-K)) j
      let D := max 1 (physicalOperatorStepBound P J ell
        (univ : Finset (RepeatedBigPrimePatternIndex (ell := ell) probes r t))
        (repeatedBigPrimePatternCut probes r t) (fun _ => k))
      ∀ i ∈ (physicalSignedHarmonicPositions (ell := ell) P probes r t Z k).image
        (fun n => n.natAbs.log2), 2*⌈L^(13/25 : ℝ)⌉₊*D ≤ 2^i := by
  filter_upwards [eventually_candidate_positive_dyadic_radius hc hb J (K+89),
    eventually_typeII_harmonic_scale_lower hb hK,
    eventually_typeII_original_harmonic_shift_small hb hK,
    eventually_ge_atTop (3 : ℝ)] with L hradius hlower hshift hL
  intro S hS ell probes r t U V hUlo hUhi hVlo hVhi k hk j hj
  dsimp only
  intro i hi
  have hlow := hlower U V hUlo hVlo j
  have hZ : 0 < typeIISmoothDyadicScale U V (U*L^(-K)) j := by
    have hp := Real.exp_pos (b*L)
    linarith
  have hzexp : Real.exp (b*L) ≤ typeIISmoothDyadicScale U V (U*L^(-K)) j := by
    have hp := Real.exp_pos (b*L)
    linarith
  have hprime (g : S) (p : ℕ) (hp : p ∈ candidatePBand (c*L) g.val) : p.Prime :=
    ((mem_dyadicPrimeBand_iff (c*L) (3/2) (9/5) g.val p).mp hp).1
  have hrad := hradius S hS ell
    (univ : Finset (RepeatedBigPrimePatternIndex (ell := ell) probes r t))
    (repeatedBigPrimePatternCut probes r t) (fun _ => k)
    (fun _ _ => actual_determinant_shift_power hL hK hk) _ hzexp
  exact physical_signed_harmonic_dyadic_radius probes r t hprime hZ k
    (hshift U V hUlo hUhi hVlo hVhi k hk j hj) hrad hi
end Bounty
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_block_moment {c C₀ : ℝ}
    (hc : 0 < c) (hC : 0 ≤ C₀) (J : ℕ) (K : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (S : Finset ℕ), S ⊆ candidatePIndices c L →
      ∀ (ell : ℕ) {I : Type} (patterns : Finset I)
        (C : I → S → Finset (Fin J)) (k : I → ℤ),
        (∀ i ∈ patterns, |(k i : ℝ)| ≤ L^K) →
          (((max 1 (physicalOperatorStepBound
            (fun g : S => candidatePBand (c*L) g.val) J ell patterns C k) : ℕ) : ℝ)
            * Real.exp (C₀ * Real.sqrt L)^2)^
              (1/(2*(Nat.ceil (L^(13/25 : ℝ)) : ℝ))) ≤ Real.exp 1 := by
  filter_upwards [eventually_candidate_positive_step_power hc
    (t := (1/2 : ℝ)) (by norm_num) (show (0 : ℝ) < 1 by norm_num) J K,
    eventually_block_sup_moment_bound (a := (13/25 : ℝ)) (d := (1/2 : ℝ))
      (by norm_num) (by norm_num) hC 1,
    Real.tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop (1 : ℝ)] with L hs hm hlog hL
  intro S hS ell I patterns C k hk
  let D := max 1 (physicalOperatorStepBound
    (fun g : S => candidatePBand (c*L) g.val) J ell patterns C k)
  have hD : (0 : ℝ) < D := by
    exact_mod_cast (lt_of_lt_of_le Nat.zero_lt_one (le_max_left _ _) : 0 < D)
  apply hm D hD
  have hstep := hs S hS ell patterns C k hk
  rw [one_mul] at hstep
  have hlogD : Real.log D ≤ L^(1/2 : ℝ) := by
    exact (Real.log_le_iff_le_exp hD).mpr hstep
  calc
    Real.log D ≤ L^(1/2 : ℝ) := hlogD
    _ ≤ 1 * L^(1/2 : ℝ) * Real.log L := by
      rw [one_mul]
      exact le_mul_of_one_le_right (Real.rpow_nonneg (zero_le_one.trans hL) _) hlog
end Bounty
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_actual_raw_block_cost {c K : ℝ}
    (hc : 0 < c) (hK : 0 ≤ K) (J : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (S : Finset ℕ), S ⊆ candidatePIndices c L →
      ∀ (ell : ℕ) (probes : S → Finset (Fin J)) (r t : Finset S),
      ∀ k ∈ Icc (-(typeIIAdmissibleDeterminantBound L K : ℤ))
        (typeIIAdmissibleDeterminantBound L K : ℤ),
      let D := max 1 (physicalOperatorStepBound
        (fun g : S => candidatePBand (c*L) g.val) J ell
        (univ : Finset (RepeatedBigPrimePatternIndex (ell := ell) probes r t))
        (repeatedBigPrimePatternCut probes r t) (fun _ => k))
      ((D : ℝ)*Real.exp ((14*Real.log 2)*Real.sqrt L)^2)^
        (1/(2*(Nat.ceil (L^(13/25 : ℝ)) : ℝ))) ≤ Real.exp 1 := by
  have hC : (0 : ℝ) ≤ 14*Real.log 2 :=
    mul_nonneg (by norm_num) (Real.log_nonneg (by norm_num))
  filter_upwards [eventually_candidate_block_moment hc hC J (K+89),
    eventually_ge_atTop (3 : ℝ)] with L hblock hL
  intro S hS ell probes r t k hk
  exact hblock S hS ell
    (univ : Finset (RepeatedBigPrimePatternIndex (ell := ell) probes r t))
    (repeatedBigPrimePatternCut probes r t) (fun _ => k)
    (fun _ _ => actual_determinant_shift_power hL hK hk)
end Bounty
open Finset
open scoped ComplexConjugate
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_pairing_cutoff_mask {X : Type*} [DecidableEq X]
    (S T : Finset X) (f g : X → ℂ) (K : X → X → ℂ)
    (hsource : ∀ x ∈ S, f x ≠ 0 → x ∈ T)
    (hedge : ∀ x ∈ S, f x ≠ 0 → ∀ y ∈ S, K x y ≠ 0 → y ∈ T) :
    (∑ x ∈ S, ∑ y ∈ S, star (f x) * K x y * g y) =
      ∑ x ∈ T, ∑ y ∈ T,
        star (if x ∈ S then f x else 0) * K x y * (if y ∈ S then g y else 0) := by
  have hleft : (∑ x ∈ S, ∑ y ∈ S, star (f x) * K x y * g y) =
      ∑ x ∈ S ∩ T, ∑ y ∈ S ∩ T, star (f x) * K x y * g y := by
    calc
      _ = ∑ x ∈ S ∩ T, ∑ y ∈ S, star (f x) * K x y * g y := by
        symm
        apply sum_subset inter_subset_left
        intro x hx hxt
        have hf : f x = 0 := by
          by_contra hn
          exact hxt (mem_inter.mpr ⟨hx, hsource x hx hn⟩)
        simp [hf]
      _ = _ := by
        apply sum_congr rfl
        intro x hx
        symm
        apply sum_subset inter_subset_left
        intro y hy hyt
        by_cases hf : f x = 0
        · simp [hf]
        · have hk : K x y = 0 := by
            by_contra hn
            exact hyt (mem_inter.mpr ⟨hy, hedge x (mem_inter.mp hx).1 hf y hy hn⟩)
          simp [hk]
  rw [hleft]
  symm
  calc
    _ = ∑ x ∈ S ∩ T, ∑ y ∈ T,
        star (if x ∈ S then f x else 0) * K x y * (if y ∈ S then g y else 0) := by
      symm
      apply sum_subset inter_subset_right
      intro x hx hxt
      have hs : x ∉ S := fun hs => hxt (mem_inter.mpr ⟨hs, hx⟩)
      simp [hs]
    _ = _ := by
      apply sum_congr rfl
      intro x hx
      simp only [if_pos (mem_inter.mp hx).1]
      calc
        _ = ∑ y ∈ S ∩ T, star (f x) * K x y * (if y ∈ S then g y else 0) := by
          symm
          apply sum_subset inter_subset_right
          intro y hy hyt
          have hs : y ∉ S := fun hs => hyt (mem_inter.mpr ⟨hs, hy⟩)
          simp [hs]
        _ = _ := by
          apply sum_congr rfl
          intro y hy
          rw [if_pos (mem_inter.mp hy).1]
end Bounty
open Finset
open scoped Classical InnerProductSpace
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalPositionMask (S : Finset ℤ) (f : ℤ → ℂ) (n : ℤ) : ℂ :=
  if n ∈ S then f n else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_unsym_operator_zero_of_far
    {G I : Type*} [Fintype G] [DecidableEq G] {P : G → Finset ℕ} {J ell : ℕ}
    (V : G → ℝ) (patterns : Finset I) (C : I → G → Finset (Fin J))
    (q : ℝ) (ζ : I → ℝ) (k : I → ℤ)
    (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (x y : PhysicalState P J ell)
    (hfar : physicalOperatorStepBound P J ell patterns C k < (y.1 - x.1).natAbs) :
    (∑ i ∈ patterns, physicalPatternKernel V (C i) q (ζ i) (k i) (K i) x y) = 0 := by
  apply sum_eq_zero
  intro i hi
  unfold physicalPatternKernel
  apply sum_eq_zero
  intro aux _
  exact physical_edge_zero_of_far V (C i) q (ζ i) (k i) (K i) aux x y
    ((le_sup (f := fun i => physicalStepBound P J ell (C i) (k i)) hi).trans_lt hfar)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_endpoint_pairing_cutoff
    {G I : Type*} [Fintype G] [DecidableEq G] {P : G → Finset ℕ} {J ell : ℕ}
    (V : G → ℝ) (hV : ∀ g, 0 < V g)
    (patterns : Finset I) (C : I → G → Finset (Fin J)) (q : ℝ)
    (ζ : I → ℝ) (k : I → ℤ)
    (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (positions starts : Finset ℤ) (radius : ℕ)
    (hstep : physicalOperatorStepBound P J ell patterns C k ≤ radius)
    (f g : ℤ → ℂ) (hf : ∀ n ∈ positions, f n ≠ 0 → n ∈ starts) :
    inner ℂ (physicalEndpointVector P V J ell q positions f)
      (physicalHilbertOperator V patterns C q ζ k K positions
        (physicalEndpointVector P V J ell q positions g)) =
      inner ℂ (physicalEndpointVector P V J ell q (reachablePositions starts radius)
        (physicalPositionMask positions f))
        (physicalHilbertOperator V patterns C q ζ k K (reachablePositions starts radius)
          (physicalEndpointVector P V J ell q (reachablePositions starts radius)
            (physicalPositionMask positions g))) := by
  simp only [physicalEndpointVector, physicalHilbertOperator]
  rw [physical_position_kernel_pairing P V hV, physical_position_kernel_pairing P V hV]
  congr 1
  let F := fun x : PhysicalState P J ell => f x.1 * (physicalDamping P J ell q x.1 : ℂ)
  let Gf := fun x : PhysicalState P J ell => g x.1 * (physicalDamping P J ell q x.1 : ℂ)
  let A := fun x y : PhysicalState P J ell =>
    ∑ i ∈ patterns, physicalPatternKernel V (C i) q (ζ i) (k i) (K i) x y
  have hs : ∀ x ∈ physicalCutoff P J ell positions, F x ≠ 0 →
      x ∈ physicalCutoff P J ell (reachablePositions starts radius) := by
    intro x hx hfx
    apply (mem_physical_cutoff _ _ _ _ _).mpr
    apply mem_reachable_positions_self _ radius
    apply hf x.1 ((mem_physical_cutoff _ _ _ _ _).mp hx)
    intro hz
    exact hfx (by simp [F, hz])
  have he : ∀ x ∈ physicalCutoff P J ell positions, F x ≠ 0 →
      ∀ y ∈ physicalCutoff P J ell positions, A x y ≠ 0 →
        y ∈ physicalCutoff P J ell (reachablePositions starts radius) := by
    intro x hx hfx y _ hxy
    apply (mem_physical_cutoff _ _ _ _ _).mpr
    apply mem_reachable_positions (hf x.1 ((mem_physical_cutoff _ _ _ _ _).mp hx) (by
      intro hz
      exact hfx (by simp [F, hz])))
    apply le_trans _ hstep
    by_contra hn
    exact hxy (physical_unsym_operator_zero_of_far V patterns C q ζ k K x y (lt_of_not_ge hn))
  simpa only [F, Gf, A, starRingEnd_apply, physicalPositionMask, mem_physical_cutoff,
    ite_mul, zero_mul] using
    finite_pairing_cutoff_mask (physicalCutoff P J ell positions)
      (physicalCutoff P J ell (reachablePositions starts radius)) F Gf A hs he
end Bounty
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalDyadicSource (j : ℕ) (f : ℤ → ℂ) (n : ℤ) : ℂ :=
  if n.natAbs.log2 = j then f n else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_dyadic_source_nonzero (j : ℕ) (f : ℤ → ℂ) {n : ℤ}
    (hn : physicalDyadicSource j f n ≠ 0) : f n ≠ 0 ∧ n.natAbs.log2 = j := by
  by_cases h : n.natAbs.log2 = j
  · exact ⟨by simpa only [physicalDyadicSource, if_pos h] using hn, h⟩
  · exact False.elim (hn (if_neg h))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_dyadic_source_scale (j : ℕ) (f : ℤ → ℂ)
    (hf : ∀ n, f n ≠ 0 → 0 < n) {n : ℤ}
    (hn : physicalDyadicSource j f n ≠ 0) :
    (2 : ℝ)^j ≤ (n : ℝ) ∧ (n : ℝ) < 2*(2 : ℝ)^j := by
  obtain ⟨hnf, hnj⟩ := physical_dyadic_source_nonzero j f hn
  have hp := hf n hnf
  have hpn : n.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr (ne_of_gt hp)
  have hb := (Nat.log2_eq_iff hpn).mp hnj
  have he : (n.natAbs : ℤ) = n := by simp only [Int.natCast_natAbs, abs_of_pos hp]
  have he' : (n.natAbs : ℝ) = n := by
    calc
      (n.natAbs : ℝ) = ((n.natAbs : ℤ) : ℝ) := by simp
      _ = (n : ℝ) := congrArg (fun z : ℤ => (z : ℝ)) he
  rw [pow_succ] at hb
  constructor
  · have hr : (2 : ℝ)^j ≤ n.natAbs := by exact_mod_cast hb.1
    simpa only [he'] using hr
  · have hr : (n.natAbs : ℝ) < (2 : ℝ)^j*2 := by exact_mod_cast hb.2
    simpa only [he', mul_comm] using hr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mellin_root_dyadic_sum
    {G I : Type*} [Fintype G] [DecidableEq G] {P : G → Finset ℕ} {J ell : ℕ}
    (V : G → ℝ) (patterns : Finset I) (C : I → G → Finset (Fin J))
    (q : ℝ) (ζ : I → ℝ) (k : I → ℤ)
    (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (positions : Finset ℤ) (f g : ℤ → ℂ) (Ψ : ℝ → ℂ) (Z : ℝ) :
    (∑ j ∈ positions.image (fun n => n.natAbs.log2),
      physicalMellinRootCorrelation V patterns C q ζ k K positions
        (physicalDyadicSource j f) g Ψ Z) =
      physicalMellinRootCorrelation V patterns C q ζ k K positions f g Ψ Z := by
  simp only [physical_mellin_root_as_atoms, ← mul_sum]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [← sum_mul]
  congr 1
  have hm : a.1.val.1.natAbs.log2 ∈ positions.image (fun n => n.natAbs.log2) :=
    mem_image_of_mem _ ((mem_physical_cutoff P J ell positions a.1.val).mp a.1.property)
  calc
    _ = ∑ j ∈ positions.image (fun n => n.natAbs.log2),
        if a.1.val.1.natAbs.log2 = j then
          physicalMellinAtomCoefficient V patterns C q ζ k K positions f g a else 0 := by
      apply sum_congr rfl
      intro j _
      unfold physicalMellinAtomCoefficient
      by_cases hj : a.1.val.1.natAbs.log2 = j <;>
        simp [physicalDyadicSource, hj]
    _ = _ := by simp [hm]
end Bounty
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalDyadicStarts (j : ℕ) : Finset ℤ := Ico ((2 : ℤ)^j) ((2 : ℤ)^(j+1))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_dyadic_source_mem_starts (j : ℕ) (f : ℤ → ℂ)
    (hf : ∀ n, f n ≠ 0 → 0 < n) {n : ℤ}
    (hn : physicalDyadicSource j f n ≠ 0) : n ∈ physicalDyadicStarts j := by
  have hb := physical_dyadic_source_scale j f hf hn
  rw [mul_comm, ← pow_succ] at hb
  apply mem_Ico.mpr
  exact_mod_cast hb
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_position_mask_mellin (S : Finset ℤ) (X Z v : ℝ) (f : ℤ → ℂ) :
    physicalPositionMask S (physicalMellinSource X Z v f) =
      physicalMellinSource X Z v (physicalPositionMask S f) := by
  funext n
  by_cases hn : n ∈ S <;> simp [physicalPositionMask, physicalMellinSource, hn]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_dyadic_mellin_pairing_cutoff
    {G I : Type*} [Fintype G] [DecidableEq G] {P : G → Finset ℕ} {J ell : ℕ}
    (V : G → ℝ) (hV : ∀ g, 0 < V g)
    (patterns : Finset I) (C : I → G → Finset (Fin J)) (q : ℝ)
    (ζ : I → ℝ) (k : I → ℤ)
    (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (positions : Finset ℤ) (radius j : ℕ)
    (hstep : physicalOperatorStepBound P J ell patterns C k ≤ radius)
    (f g : ℤ → ℂ) (hf : ∀ n, f n ≠ 0 → 0 < n) (X Z v : ℝ) :
    physicalMellinPairing V patterns C q ζ k K positions (physicalDyadicSource j f) g X Z v =
      physicalMellinPairing V patterns C q ζ k K
        (reachablePositions (physicalDyadicStarts j) radius)
        (physicalPositionMask positions (physicalDyadicSource j f))
        (physicalPositionMask positions g) X Z v := by
  unfold physicalMellinPairing
  rw [← physical_position_mask_mellin]
  apply physical_endpoint_pairing_cutoff V hV patterns C q (fun i => ζ i - v) k K
    positions (physicalDyadicStarts j) radius hstep
  intro n _ hn
  apply physical_dyadic_source_mem_starts j f hf
  intro hz
  exact hn (physical_mellin_source_zero X Z v _ n hz)
end Bounty
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_reachable_dyadic_bounds (j radius : ℕ) {n : ℤ}
    (hn : n ∈ reachablePositions (physicalDyadicStarts j) radius) :
    (2 : ℤ)^j - radius ≤ n ∧ n < (2 : ℤ)^(j+1) + radius := by
  obtain ⟨m, hm, hn⟩ := mem_biUnion.mp hn
  have hm' := mem_Ico.mp hm
  have hn' := mem_Icc.mp hn
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_reachable_dyadic_range (j radius : ℕ) (hr : radius ≤ 2^j) :
    ∀ n ∈ reachablePositions (physicalDyadicStarts j) radius,
      0 ≤ n ∧ n ≤ ((2^(j+1) + radius : ℕ) : ℤ) := by
  intro n hn
  have hb := physical_reachable_dyadic_bounds j radius hn
  have hr' : (radius : ℤ) ≤ (2 : ℤ)^j := by exact_mod_cast hr
  have he : ((2^(j+1)+radius : ℕ) : ℤ) = (2 : ℤ)^(j+1)+radius := by push_cast; rfl
  rw [he]
  omega
end Bounty
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_phase_positive_endpoint_norm_le
    (pool : Finset ℕ) (α β γ : ℕ → ℂ) (a : ℝ) (n : ℤ) :
    ‖physicalPhase a n.natAbs * positiveInvariantEndpoint pool α β γ n‖ ≤
      ‖invariantTripleEndpoint pool α β γ n.natAbs‖ := by
  rw [norm_mul, physical_phase_norm, one_mul]
  by_cases hn : 0 < n <;> simp [positiveInvariantEndpoint, hn]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_masked_phase_endpoint_norm_le
    (S : Finset ℤ) (pool : Finset ℕ) (α β γ : ℕ → ℂ) (a : ℝ) (n : ℤ) :
    ‖physicalPositionMask S
      (fun n => physicalPhase a n.natAbs * positiveInvariantEndpoint pool α β γ n) n‖ ≤
      ‖invariantTripleEndpoint pool α β γ n.natAbs‖ := by
  by_cases hn : n ∈ S
  · simpa only [physicalPositionMask, if_pos hn] using
      physical_phase_positive_endpoint_norm_le pool α β γ a n
  · simp only [physicalPositionMask, if_neg hn, norm_zero, norm_nonneg]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_masked_dyadic_mellin_endpoint_norm_le
    (S : Finset ℤ) (pool : Finset ℕ) (α β γ : ℕ → ℂ) (a Z v : ℝ) (j : ℕ) (n : ℤ) :
    ‖physicalMellinSource ((2 : ℝ)^j) Z v
      (physicalPositionMask S (physicalDyadicSource j
        (fun n => physicalPhase a n.natAbs * positiveInvariantEndpoint pool α β γ n))) n‖ ≤
      ‖invariantTripleEndpoint pool α β γ n.natAbs‖ := by
  let f := fun n : ℤ => physicalPhase a n.natAbs * positiveInvariantEndpoint pool α β γ n
  let F := physicalPositionMask S (physicalDyadicSource j f)
  change ‖physicalMellinSource ((2 : ℝ)^j) Z v F n‖ ≤ _
  have hnorm : ‖F n‖ ≤ ‖invariantTripleEndpoint pool α β γ n.natAbs‖ := by
    by_cases hn : n ∈ S
    · by_cases hj : n.natAbs.log2 = j
      · simpa only [F, physicalPositionMask, if_pos hn, physicalDyadicSource, if_pos hj, f] using
          physical_phase_positive_endpoint_norm_le pool α β γ a n
      · simp only [F, physicalPositionMask, if_pos hn, physicalDyadicSource, if_neg hj, norm_zero, norm_nonneg]
    · simp only [F, physicalPositionMask, if_neg hn, norm_zero, norm_nonneg]
  by_cases hn : F n = 0
  · rw [physical_mellin_source_zero _ _ _ _ _ hn, norm_zero]
    exact norm_nonneg _
  · have hd : physicalDyadicSource j f n ≠ 0 := by
      intro hz
      exact hn (by simp [F, physicalPositionMask, hz])
    have hp : ∀ n, f n ≠ 0 → 0 < n := by
      intro n hn
      apply positive_invariant_endpoint_nonzero pool α β γ
      intro hz
      exact hn (by simp [f, hz])
    have hb := (physical_dyadic_source_scale j f hp hd).1
    have hx : (0 : ℝ) < 2^j := by positivity
    have hnpos : (0 : ℝ) < n := hx.trans_le hb
    rw [physical_mellin_source_norm, abs_of_nonneg (div_nonneg hx.le hnpos.le)]
    exact (mul_le_of_le_one_left (norm_nonneg _) ((div_le_one hnpos).mpr hb)).trans hnorm
end Bounty
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_dyadic_starts_card (j : ℕ) : (physicalDyadicStarts j).card = 2^j := by
  simp only [physicalDyadicStarts, Int.card_Ico, pow_succ]
  rw [show (2 : ℤ)^j*2 - 2^j = 2^j by ring]
  norm_cast
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_raw_dyadic_source_support (S : Finset ℤ)
    (pool : Finset ℕ) (α β γ : ℕ → ℂ) (a Z v : ℝ) (j : ℕ) {n : ℤ}
    (hn : n ∉ physicalDyadicStarts j) :
    physicalMellinSource ((2 : ℝ)^j) Z v
      (physicalPositionMask S (physicalDyadicSource j
        (fun n => physicalPhase a n.natAbs * positiveInvariantEndpoint pool α β γ n))) n = 0 := by
  apply physical_mellin_source_zero
  by_cases hS : n ∈ S
  · rw [physicalPositionMask, if_pos hS]
    by_contra hne
    apply hn
    apply physical_dyadic_source_mem_starts j _ _ hne
    intro m hm
    apply positive_invariant_endpoint_nonzero pool α β γ
    intro hz
    exact hm (by rw [hz, mul_zero])
  · simp only [physicalPositionMask, if_neg hS]
end Bounty
open Finset
open scoped BigOperators InnerProductSpace
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_alternating_root_moment_nonneg
    {G I : Type*} [Fintype G] [DecidableEq G] {P : G → Finset ℕ} {J ell : ℕ}
    (V : G → ℝ) (hV : ∀ g, 0 < V g) (patterns : Finset I)
    (C : I → G → Finset (Fin J)) (q : ℝ) (ζ : I → ℝ) (k : I → ℤ)
    (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (starts : Finset ℤ) (R b : ℕ) (hR : 0 < R) :
    0 ≤ (physicalRootMoment V patterns C q
      (fun j i => if j % 2 = 0 then -ζ i else ζ i)
      (fun j i => if j % 2 = 0 then -k i else k i)
      (fun j i a c aux => if j % 2 = 0 then (starRingEnd ℂ) (K i c a aux) else K i a c aux)
      starts (2*R-1) b).re := by
  rw [physical_root_moment_re_eq_fiber_gram V hV patterns C q ζ k K starts R b hR]
  apply div_nonneg _ (Nat.cast_nonneg _)
  apply sum_nonneg
  intro n _
  apply positive_spectral_moment_nonneg _ (LinearMap.isSymmetric_self_comp_adjoint _)
  intro v
  rw [LinearMap.comp_apply, ← LinearMap.adjoint_inner_left]
  exact inner_self_nonneg (𝕜 := ℂ)
end Bounty
open Finset
open scoped Classical
namespace Bounty
section
variable {G : Type*} [Fintype G] [DecidableEq G]
    (P : G → Finset ℕ) (hP : Pairwise (fun g h => Disjoint (P g) (P h)))
    (hprime : ∀ g p, p ∈ P g → p.Prime)
    (V : G → ℝ) (hV : ∀ g, 0 < V g) (hMass : ∀ g, ∑ p ∈ P g, 1/(p : ℝ) = V g)
    (pool : Finset ℕ) (hpool : ∀ g, P g ⊆ pool) (α β γ : ℕ → ℂ)
    {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hα : ∀ m, ‖α m‖ ≤ A) (hβ : ∀ p, ‖β p‖ ≤ B) (hγ : ∀ r, ‖γ r‖ ≤ C)
    (J ell : ℕ) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (S : Finset ℤ) (j radius : ℕ) (hr : radius ≤ 2^j) (a Z v : ℝ)
include hP hprime hV hMass hpool hA hB hC hα hβ hγ hq0 hq1 hr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_raw_mellin_source_endpoint_norm :
    ‖physicalEndpointVector P V J ell q (reachablePositions (physicalDyadicStarts j) radius)
      (physicalMellinSource ((2 : ℝ)^j) Z v
        (physicalPositionMask S (physicalDyadicSource j
          (fun n => physicalPhase a n.natAbs * positiveInvariantEndpoint pool α β γ n))))‖ ≤
      A*B*C * Real.sqrt (2^(j+1)+radius : ℕ) * (1+Real.log (2^(j+1)+radius : ℕ))^8 := by
  apply physical_invariant_endpoint_norm P hP hprime V hV hMass pool hpool α β γ
    hA hB hC hα hβ hγ J ell hq0 hq1 _ (2^(j+1)+radius)
    (physical_reachable_dyadic_range j radius hr)
  intro n _
  exact physical_masked_dyadic_mellin_endpoint_norm_le S pool α β γ a Z v j n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_raw_target_endpoint_norm :
    ‖physicalEndpointVector P V J ell q (reachablePositions (physicalDyadicStarts j) radius)
      (physicalPositionMask S
        (fun n => physicalPhase a n.natAbs * positiveInvariantEndpoint pool α β γ n))‖ ≤
      A*B*C * Real.sqrt (2^(j+1)+radius : ℕ) * (1+Real.log (2^(j+1)+radius : ℕ))^8 := by
  apply physical_invariant_endpoint_norm P hP hprime V hV hMass pool hpool α β γ
    hA hB hC hα hβ hγ J ell hq0 hq1 _ (2^(j+1)+radius)
    (physical_reachable_dyadic_range j radius hr)
  intro n _
  exact physical_masked_phase_endpoint_norm_le S pool α β γ a n
end
end Bounty
open Finset
open scoped Classical InnerProductSpace
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_raw_dyadic_gram_bound
    {G I : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (hP : Pairwise (fun g h => Disjoint (P g) (P h)))
    (hprime : ∀ g p, p ∈ P g → p.Prime)
    (V : G → ℝ) (hV : ∀ g, 0 < V g) (hMass : ∀ g, ∑ p ∈ P g, 1/(p : ℝ) = V g)
    (patterns : Finset I) (C : I → G → Finset (Fin J)) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ζ : I → ℝ) (k : I → ℤ)
    (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (pool : Finset ℕ) (hpool : ∀ g, P g ⊆ pool) (α β γ α' β' γ' : ℕ → ℂ)
    {A B C₀ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C₀)
    (hα : ∀ m, ‖α m‖ ≤ A) (hβ : ∀ p, ‖β p‖ ≤ B) (hγ : ∀ r, ‖γ r‖ ≤ C₀)
    (hα' : ∀ m, ‖α' m‖ ≤ A) (hβ' : ∀ p, ‖β' p‖ ≤ B) (hγ' : ∀ r, ‖γ' r‖ ≤ C₀)
    (S : Finset ℤ) (j R b D : ℕ) (hR : 2 ≤ R) (hD : 0 < D)
    (hstep : physicalOperatorStepBound P J ell patterns C k ≤ D)
    (hr : 2*R*b ≤ 2^j) (a c Z v : ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hfM : ∀ n ∈ physicalDyadicStarts j, ‖invariantTripleEndpoint pool α β γ n.natAbs‖ ≤ M) :
    let f := physicalPositionMask S (physicalDyadicSource j
      (fun n => physicalPhase a n.natAbs * positiveInvariantEndpoint pool α β γ n))
    let g := physicalPositionMask S
      (fun n => physicalPhase c n.natAbs * positiveInvariantEndpoint pool α' β' γ' n)
    let E := A*B*C₀ * Real.sqrt (2^(j+1)+2*R*b : ℕ) * (1+Real.log (2^(j+1)+2*R*b : ℕ))^8
    let moment := physicalRootMoment V patterns C q
      (fun e i => if e % 2 = 0 then -(ζ i-v) else ζ i-v)
      (fun e i => if e % 2 = 0 then -k i else k i)
      (fun e i x y aux => if e % 2 = 0 then (starRingEnd ℂ) (K i y x aux) else K i x y aux)
      (physicalDyadicStarts j) (2*R-1) b
    ‖physicalMellinPairing V patterns C q ζ k K
      (reachablePositions (physicalDyadicStarts j) (2*R*b)) f g ((2 : ℝ)^j) Z v‖ ≤
      ((D : ℝ)*M^2)^(1/(2*(R : ℝ))) * (3*E^2)^(1/2 : ℝ) *
        (E^2)^((1-1/(R : ℝ))/2) * ((2 : ℝ)^j*moment.re)^(1/(2*(R : ℝ))) := by
  dsimp only
  have hs := physical_raw_mellin_source_endpoint_norm P hP hprime V hV hMass pool hpool
    α β γ hA hB hC hα hβ hγ J ell hq0 hq1 S j (2*R*b) hr a Z v
  have ht := physical_raw_target_endpoint_norm P hP hprime V hV hMass pool hpool
    α' β' γ' hA hB hC hα' hβ' hγ' J ell hq0 hq1 S j (2*R*b) hr c
  have hm := physical_alternating_root_moment_nonneg V hV patterns C q
    (fun i => ζ i-v) k K (physicalDyadicStarts j) R b (by omega)
  have hp := physical_endpoint_block_gram_bound V hV patterns C hq0 hq1
    (fun i => ζ i-v) k K (physicalDyadicStarts j) R b D hR hD hstep
    (physicalMellinSource ((2 : ℝ)^j) Z v (physicalPositionMask S (physicalDyadicSource j
      (fun n => physicalPhase a n.natAbs * positiveInvariantEndpoint pool α β γ n))))
    (physicalPositionMask S
      (fun n => physicalPhase c n.natAbs * positiveInvariantEndpoint pool α' β' γ' n))
    (fun n _ hn => physical_raw_dyadic_source_support S pool α β γ a Z v j hn) hM
    (fun n hn => (physical_masked_dyadic_mellin_endpoint_norm_le S pool α β γ a Z v j n).trans (hfM n hn))
  dsimp only at hp
  rw [physical_dyadic_starts_card, Nat.cast_pow, Nat.cast_ofNat] at hp
  apply hp.trans
  have hR1 : (1 : ℝ) ≤ R := by exact_mod_cast (by omega : 1 ≤ R)
  have htheta : 0 ≤ (1-1/(R : ℝ))/2 := by
    have hdiv := (div_le_one (lt_of_lt_of_le zero_lt_one hR1)).mpr hR1
    linarith
  gcongr
end Bounty
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadic_sqrt_energy_sq_le {N X C U : ℝ} (hN : 0 ≤ N) (hX : 0 ≤ X)
    (hC : 0 ≤ C) (hNbound : N ≤ 4*X) (hU : 2*C ≤ U) :
    (C * Real.sqrt N)^2 ≤ X*U^2 := by
  calc
    _ = C^2*N := by rw [mul_pow, Real.sq_sqrt hN]
    _ ≤ C^2*(4*X) := mul_le_mul_of_nonneg_left hNbound (sq_nonneg C)
    _ = X*(2*C)^2 := by ring
    _ ≤ X*U^2 := by gcongr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_dyadic_endpoint_energy_sq (j radius : ℕ) (hr : radius ≤ 2^j)
    {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C) :
    (A*B*C * Real.sqrt (2^(j+1)+radius : ℕ) * (1+Real.log (2^(j+1)+radius : ℕ))^8)^2 ≤
      (2 : ℝ)^j * (max 1 (2*(A*B*C*(1+Real.log (2^(j+1)+radius : ℕ))^8)))^2 := by
  have hN : ((2^(j+1)+radius : ℕ) : ℝ) ≤ 4*(2 : ℝ)^j := by
    have hr' : (radius : ℝ) ≤ (2 : ℝ)^j := by exact_mod_cast hr
    push_cast
    rw [pow_succ]
    linarith [show 0 ≤ (2 : ℝ)^j by positivity]
  have hs := dyadic_sqrt_energy_sq_le (Nat.cast_nonneg (2^(j+1)+radius))
    (show 0 ≤ (2 : ℝ)^j by positivity)
    (show 0 ≤ A*B*C*(1+Real.log (2^(j+1)+radius : ℕ))^8 by positivity)
    hN (le_max_right 1 (2*(A*B*C*(1+Real.log (2^(j+1)+radius : ℕ))^8)))
  convert hs using 1
  ring
end Bounty
open Finset
open scoped Classical InnerProductSpace
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_raw_dyadic_moment_decay
    {G I : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (hP : Pairwise (fun g h => Disjoint (P g) (P h)))
    (hprime : ∀ g p, p ∈ P g → p.Prime)
    (V : G → ℝ) (hV : ∀ g, 0 < V g) (hMass : ∀ g, ∑ p ∈ P g, 1/(p : ℝ) = V g)
    (patterns : Finset I) (C : I → G → Finset (Fin J)) {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (ζ : I → ℝ) (k : I → ℤ)
    (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (pool : Finset ℕ) (hpool : ∀ g, P g ⊆ pool) (α β γ α' β' γ' : ℕ → ℂ)
    {A B C₀ : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C₀)
    (hα : ∀ m, ‖α m‖ ≤ A) (hβ : ∀ p, ‖β p‖ ≤ B) (hγ : ∀ r, ‖γ r‖ ≤ C₀)
    (hα' : ∀ m, ‖α' m‖ ≤ A) (hβ' : ∀ p, ‖β' p‖ ≤ B) (hγ' : ∀ r, ‖γ' r‖ ≤ C₀)
    (S : Finset ℤ) (j R b D : ℕ) (hR : 2 ≤ R) (hD : 0 < D)
    (hstep : physicalOperatorStepBound P J ell patterns C k ≤ D)
    (hr : 2*R*b ≤ 2^j) (a c Z v : ℝ) {M : ℝ} (hM : 0 ≤ M)
    (hfM : ∀ n ∈ physicalDyadicStarts j, ‖invariantTripleEndpoint pool α β γ n.natAbs‖ ≤ M)
    {B₀ T : ℝ} (hB₀ : 0 ≤ B₀) (hT : 0 ≤ T)
    (hblock : ((D : ℝ)*M^2)^(1/(2*(R : ℝ))) ≤ B₀)
    (hmoment : (physicalRootMoment V patterns C q
      (fun e i => if e % 2 = 0 then -(ζ i-v) else ζ i-v)
      (fun e i => if e % 2 = 0 then -k i else k i)
      (fun e i x y aux => if e % 2 = 0 then (starRingEnd ℂ) (K i y x aux) else K i x y aux)
      (physicalDyadicStarts j) (2*R-1) b).re ≤ T^(2*R)) :
    let f := physicalPositionMask S (physicalDyadicSource j
      (fun n => physicalPhase a n.natAbs * positiveInvariantEndpoint pool α β γ n))
    let g := physicalPositionMask S
      (fun n => physicalPhase c n.natAbs * positiveInvariantEndpoint pool α' β' γ' n)
    let U := max 1 (2*(A*B*C₀*(1+Real.log (2^(j+1)+2*R*b : ℕ))^8))
    ‖physicalMellinPairing V patterns C q ζ k K
      (reachablePositions (physicalDyadicStarts j) (2*R*b)) f g ((2 : ℝ)^j) Z v‖ ≤
      B₀ * Real.sqrt 3 * (2 : ℝ)^j * U^2 * T := by
  dsimp only
  have hp := physical_raw_dyadic_gram_bound P hP hprime V hV hMass patterns C hq0 hq1
    ζ k K pool hpool α β γ α' β' γ' hA hB hC hα hβ hγ hα' hβ' hγ'
    S j R b D hR hD hstep hr a c Z v hM hfM
  dsimp only at hp
  have hm := physical_alternating_root_moment_nonneg V hV patterns C q
    (fun i => ζ i-v) k K (physicalDyadicStarts j) R b (by omega)
  have he := physical_dyadic_endpoint_energy_sq j (2*R*b) hr hA hB hC
  apply hp.trans
  apply block_gram_of_energy_bounds (by omega : 1 ≤ R)
    (sq_nonneg _) (sq_nonneg _) (mul_nonneg (by positivity) hm)
    hB₀ (by positivity) (le_max_left _ _) hT hblock he he
  exact mul_le_mul_of_nonneg_left hmoment (by positivity)
end Bounty
open Finset MeasureTheory
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_dyadic_mellin_sum_cutoff
    {G I : Type*} [Fintype G] [DecidableEq G] {P : G → Finset ℕ} {J ell : ℕ}
    (V : G → ℝ) (hV : ∀ g, 0 < V g)
    (patterns : Finset I) (C : I → G → Finset (Fin J)) (q : ℝ)
    (ζ : I → ℝ) (k : I → ℤ)
    (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (positions : Finset ℤ) (radius : ℕ)
    (hstep : physicalOperatorStepBound P J ell patterns C k ≤ radius)
    (f g : ℤ → ℂ) (hf : ∀ n, f n ≠ 0 → 0 < n)
    (s : Finset ℕ) (Z : ℝ) (ρ : ℝ → ℂ) (ν : ℝ → ℝ) :
    (∑ j ∈ s, (((2 : ℝ)^j : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, ρ v *
      physicalMellinPairing V patterns C q ζ k K positions
        (physicalDyadicSource j f) g ((2 : ℝ)^j) Z (ν v)) =
    ∑ j ∈ s, (((2 : ℝ)^j : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, ρ v *
      physicalMellinPairing V patterns C q ζ k K
        (reachablePositions (physicalDyadicStarts j) radius)
        (physicalPositionMask positions (physicalDyadicSource j f))
        (physicalPositionMask positions g) ((2 : ℝ)^j) Z (ν v) := by
  apply sum_congr rfl
  intro j _
  apply congrArg (fun z : ℂ => (((2 : ℝ)^j : ℝ) : ℂ)⁻¹ * z)
  apply integral_congr_ae
  filter_upwards [] with v
  apply congrArg (fun z : ℂ => ρ v * z)
  exact physical_dyadic_mellin_pairing_cutoff V hV patterns C q ζ k K
    positions radius j hstep f g hf ((2 : ℝ)^j) Z (ν v)
end Bounty
open Finset MeasureTheory
open scoped Classical
namespace Bounty
section
variable {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ) (probes : G → Finset (Fin J))
    (r t : Finset G) (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ)
    (a b Z : ℝ) (k : ℤ) (pool : Finset ℕ) (α β γ α' β' γ' : ℕ → ℂ)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (hprime : ∀ g p, p ∈ P g → p.Prime) (hpool : ∀ g, P g ⊆ pool)
    (hV : ∀ g, 0 < V g) (hZ : 0 < Z)
    (positions : Finset ℤ)
    (hclosure : physicalSignedHarmonicPositions (ell := ell) P probes r t Z k ⊆ positions)
include hdis hprime hpool hV hZ hclosure
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_signed_harmonic_residual_dyadic_mellin :
    physicalSignedPositiveHarmonicResidual (ell := ell) P V probes r t hrt Q h ξ a b Z k pool α β γ α' β' γ' =
      ∑ j ∈ positions.image (fun n => n.natAbs.log2),
        (((2 : ℝ)^j : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, harmonicLogFourier v *
          physicalMellinPairing V (univ : Finset (RepeatedBigPrimePatternIndex (ell := ell) probes r t))
            (repeatedBigPrimePatternCut probes r t) (1/2) (fun _ => -(a+b)) (fun _ => k)
            (physicalRootPrimeKernel P V probes r t hrt Q h ξ) positions
            (physicalDyadicSource j
              (fun n => physicalPhase (-a) n.natAbs * positiveInvariantEndpoint pool α β γ n))
            (fun n => physicalPhase b n.natAbs * positiveInvariantEndpoint pool α' β' γ' n)
            ((2 : ℝ)^j) Z (2*Real.pi*v) := by
  rw [physical_signed_harmonic_residual_eq_root P V probes r t hrt Q h ξ a b Z k pool
    α β γ α' β' γ' hdis hprime hpool hZ positions hclosure,
    ← physical_mellin_root_dyadic_sum]
  apply sum_congr rfl
  intro j _
  apply physical_mellin_root_eq_integral (fun g p hp => (hprime g p hp).pos) V hV
    _ _ (by norm_num) _ _ _ positions _ _ _ ((2 : ℝ)^j) Z (by positivity) hZ harmonicLogFourier
    (fun v => 2*Real.pi*v) harmonic_log_fourier_integrable (by fun_prop)
    (fun x => (typeIIHarmonicDyadic x : ℂ)) (fun _ ht => harmonic_dyadic_mellin_representation ht)
  intro n _ hn
  have hf := (physical_dyadic_source_nonzero j _ hn).1
  apply positive_invariant_endpoint_nonzero pool α β γ
  intro hz
  exact hf (by rw [hz, mul_zero])
end
end Bounty
open Finset MeasureTheory
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_signed_harmonic_residual_local_mellin
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ) (probes : G → Finset (Fin J))
    (r t : Finset G) (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ)
    (a b Z : ℝ) (k : ℤ) (pool : Finset ℕ) (α β γ α' β' γ' : ℕ → ℂ)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (hprime : ∀ g p, p ∈ P g → p.Prime) (hpool : ∀ g, P g ⊆ pool)
    (hV : ∀ g, 0 < V g) (hZ : 0 < Z)
    (positions : Finset ℤ)
    (hclosure : physicalSignedHarmonicPositions (ell := ell) P probes r t Z k ⊆ positions)
    (radius : ℕ)
    (hstep : physicalOperatorStepBound P J ell
      (univ : Finset (RepeatedBigPrimePatternIndex (ell := ell) probes r t))
      (repeatedBigPrimePatternCut probes r t) (fun _ => k) ≤ radius) :
    physicalSignedPositiveHarmonicResidual (ell := ell) P V probes r t hrt Q h ξ a b Z k pool α β γ α' β' γ' =
      ∑ j ∈ positions.image (fun n => n.natAbs.log2),
        (((2 : ℝ)^j : ℝ) : ℂ)⁻¹ * ∫ v : ℝ, harmonicLogFourier v *
          physicalMellinPairing V (univ : Finset (RepeatedBigPrimePatternIndex (ell := ell) probes r t))
            (repeatedBigPrimePatternCut probes r t) (1/2) (fun _ => -(a+b)) (fun _ => k)
            (physicalRootPrimeKernel P V probes r t hrt Q h ξ)
            (reachablePositions (physicalDyadicStarts j) radius)
            (physicalPositionMask positions (physicalDyadicSource j
              (fun n => physicalPhase (-a) n.natAbs * positiveInvariantEndpoint pool α β γ n)))
            (physicalPositionMask positions
              (fun n => physicalPhase b n.natAbs * positiveInvariantEndpoint pool α' β' γ' n))
            ((2 : ℝ)^j) Z (2*Real.pi*v) := by
  refine (physical_signed_harmonic_residual_dyadic_mellin P V probes r t hrt Q h ξ a b Z k pool
    α β γ α' β' γ' hdis hprime hpool hV hZ positions hclosure).trans ?_
  apply physical_dyadic_mellin_sum_cutoff V hV _ _ _ _ _ _ positions radius hstep
  intro n hn
  apply positive_invariant_endpoint_nonzero pool α β γ
  intro hz
  exact hn (by rw [hz, mul_zero])
end Bounty
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_actual_dyadic_moment_bound
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ) (probes : G → Finset (Fin J))
    (r t : Finset G) (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ)
    (a b Z : ℝ) (k : ℤ) (pool : Finset ℕ) (α β γ α' β' γ' : ℕ → ℂ)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (hprime : ∀ g p, p ∈ P g → p.Prime) (hpool : ∀ g, P g ⊆ pool)
    (hV : ∀ g, 0 < V g) (hMass : ∀ g, ∑ p ∈ P g, 1/(p : ℝ) = V g)
    {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hα : ∀ n, ‖α n‖ ≤ A) (hβ : ∀ n, ‖β n‖ ≤ B) (hγ : ∀ n, ‖γ n‖ ≤ C)
    (hα' : ∀ n, ‖α' n‖ ≤ A) (hβ' : ∀ n, ‖β' n‖ ≤ B) (hγ' : ∀ n, ‖γ' n‖ ≤ C)
    (positions : Finset ℤ) (j R D : ℕ) (hR : 2 ≤ R) (hD : 0 < D)
    (hstep : physicalOperatorStepBound P J ell
      (univ : Finset (RepeatedBigPrimePatternIndex (ell := ell) probes r t))
      (repeatedBigPrimePatternCut probes r t) (fun _ => k) ≤ D)
    (hr : 2*R*D ≤ 2^j) (v : ℝ) {M B₀ T : ℝ} (hM : 0 ≤ M) (hB₀ : 0 ≤ B₀) (hT : 0 ≤ T)
    (hsource : ∀ n ∈ physicalDyadicStarts j, ‖invariantTripleEndpoint pool α β γ n.natAbs‖ ≤ M)
    (hblock : ((D : ℝ)*M^2)^(1/(2*(R : ℝ))) ≤ B₀)
    (hmoment : (physicalRootMoment V
      (univ : Finset (RepeatedBigPrimePatternIndex (ell := ell) probes r t))
      (repeatedBigPrimePatternCut probes r t) (1/2)
      (fun e _ => if e % 2 = 0 then -(-(a+b)-2*Real.pi*v) else -(a+b)-2*Real.pi*v)
      (fun e _ => if e % 2 = 0 then -k else k)
      (fun e i x y aux => if e % 2 = 0 then
        (starRingEnd ℂ) (physicalRootPrimeKernel P V probes r t hrt Q h ξ i y x aux)
        else physicalRootPrimeKernel P V probes r t hrt Q h ξ i x y aux)
      (physicalDyadicStarts j) (2*R-1) D).re ≤ T^(2*R)) :
    ‖physicalMellinPairing V
      (univ : Finset (RepeatedBigPrimePatternIndex (ell := ell) probes r t))
      (repeatedBigPrimePatternCut probes r t) (1/2) (fun _ => -(a+b)) (fun _ => k)
      (physicalRootPrimeKernel P V probes r t hrt Q h ξ)
      (reachablePositions (physicalDyadicStarts j) (2*R*D))
      (physicalPositionMask positions (physicalDyadicSource j
        (fun n => physicalPhase (-a) n.natAbs * positiveInvariantEndpoint pool α β γ n)))
      (physicalPositionMask positions
        (fun n => physicalPhase b n.natAbs * positiveInvariantEndpoint pool α' β' γ' n))
      ((2 : ℝ)^j) Z (2*Real.pi*v)‖ ≤
      (2 : ℝ)^j * (B₀ * Real.sqrt 3 *
        (max 1 (2*(A*B*C*(1+Real.log (2^(j+1)+2*R*D : ℕ))^8)))^2 * T) := by
  have hp := physical_raw_dyadic_moment_decay P hdis hprime V hV hMass
    (univ : Finset (RepeatedBigPrimePatternIndex (ell := ell) probes r t))
    (repeatedBigPrimePatternCut probes r t) (by norm_num : (0 : ℝ) ≤ 1/2)
    (by norm_num : (1/2 : ℝ) ≤ 1) (fun _ => -(a+b)) (fun _ => k)
    (physicalRootPrimeKernel P V probes r t hrt Q h ξ) pool hpool α β γ α' β' γ'
    hA hB hC hα hβ hγ hα' hβ' hγ' positions j R D D hR hD hstep hr
    (-a) b Z (2*Real.pi*v) hM hsource hB₀ hT hblock hmoment
  dsimp only at hp
  convert hp using 1
  ring
end Bounty
open Finset MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadic_mellin_sum_norm_le_envelope {I : Type*} (S : Finset I) (X : I → ℝ)
    (hX : ∀ i ∈ S, 0 < X i) (F : I → ℝ → ℂ) (g : ℝ → ℂ) (B : I → ℝ → ℝ)
    (hB : ∀ i ∈ S, Integrable (fun v => ‖g v‖ * B i v))
    (hF : ∀ i ∈ S, ∀ᵐ v : ℝ, ‖F i v‖ ≤ X i * B i v) :
    ‖∑ i ∈ S, (X i : ℂ)⁻¹ * ∫ v : ℝ, g v * F i v‖ ≤
      ∑ i ∈ S, ∫ v : ℝ, ‖g v‖ * B i v := by
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i hi
  have hb : ‖∫ v : ℝ, g v * F i v‖ ≤ X i * ∫ v : ℝ, ‖g v‖ * B i v := by
    calc
      _ ≤ ∫ v : ℝ, X i * (‖g v‖ * B i v) := by
        apply norm_integral_le_of_norm_le ((hB i hi).const_mul (X i))
        filter_upwards [hF i hi] with v hv
        rw [norm_mul]
        calc
          _ ≤ ‖g v‖ * (X i * B i v) := mul_le_mul_of_nonneg_left hv (norm_nonneg _)
          _ = _ := by ring
      _ = _ := integral_const_mul _ _
  rw [norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (hX i hi).le]
  calc
    _ ≤ (X i)⁻¹ * (X i * ∫ v : ℝ, ‖g v‖ * B i v) :=
      mul_le_mul_of_nonneg_left hb (inv_nonneg.mpr (hX i hi).le)
    _ = _ := by rw [← mul_assoc, inv_mul_cancel₀ (hX i hi).ne', one_mul]
end Bounty
open Finset MeasureTheory
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_residual_local_envelope
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ) (probes : G → Finset (Fin J))
    (r t : Finset G) (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ)
    (a b Z : ℝ) (k : ℤ) (pool : Finset ℕ) (α β γ α' β' γ' : ℕ → ℂ)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (hprime : ∀ g p, p ∈ P g → p.Prime) (hpool : ∀ g, P g ⊆ pool)
    (hV : ∀ g, 0 < V g) (hZ : 0 < Z) (positions : Finset ℤ)
    (hclosure : physicalSignedHarmonicPositions (ell := ell) P probes r t Z k ⊆ positions)
    (radius : ℕ)
    (hstep : physicalOperatorStepBound P J ell
      (univ : Finset (RepeatedBigPrimePatternIndex (ell := ell) probes r t))
      (repeatedBigPrimePatternCut probes r t) (fun _ => k) ≤ radius)
    (B : ℕ → ℝ → ℝ)
    (hB : ∀ j ∈ positions.image (fun n => n.natAbs.log2),
      Integrable (fun v => ‖harmonicLogFourier v‖ * B j v))
    (hpair : ∀ j ∈ positions.image (fun n => n.natAbs.log2), ∀ᵐ v : ℝ,
      ‖physicalMellinPairing V
        (univ : Finset (RepeatedBigPrimePatternIndex (ell := ell) probes r t))
        (repeatedBigPrimePatternCut probes r t) (1/2) (fun _ => -(a+b)) (fun _ => k)
        (physicalRootPrimeKernel P V probes r t hrt Q h ξ)
        (reachablePositions (physicalDyadicStarts j) radius)
        (physicalPositionMask positions (physicalDyadicSource j
          (fun n => physicalPhase (-a) n.natAbs * positiveInvariantEndpoint pool α β γ n)))
        (physicalPositionMask positions
          (fun n => physicalPhase b n.natAbs * positiveInvariantEndpoint pool α' β' γ' n))
        ((2 : ℝ)^j) Z (2*Real.pi*v)‖ ≤ (2 : ℝ)^j * B j v) :
    ‖physicalSignedPositiveHarmonicResidual (ell := ell) P V probes r t hrt Q h ξ a b Z k
      pool α β γ α' β' γ'‖ ≤
        ∑ j ∈ positions.image (fun n => n.natAbs.log2), ∫ v : ℝ, ‖harmonicLogFourier v‖ * B j v := by
  rw [physical_signed_harmonic_residual_local_mellin P V probes r t hrt Q h ξ a b Z k
    pool α β γ α' β' γ' hdis hprime hpool hV hZ positions hclosure radius hstep]
  exact dyadic_mellin_sum_norm_le_envelope _ (fun j => (2 : ℝ)^j)
    (fun _ _ => by positivity) _ harmonicLogFourier B hB hpair
end Bounty
open Finset MeasureTheory
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_residual_common_envelope
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ) (probes : G → Finset (Fin J))
    (r t : Finset G) (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ)
    (a b Z : ℝ) (k : ℤ) (pool : Finset ℕ) (α β γ α' β' γ' : ℕ → ℂ)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (hprime : ∀ g p, p ∈ P g → p.Prime) (hpool : ∀ g, P g ⊆ pool)
    (hV : ∀ g, 0 < V g) (hZ : 0 < Z) (positions : Finset ℤ)
    (hclosure : physicalSignedHarmonicPositions (ell := ell) P probes r t Z k ⊆ positions)
    (radius : ℕ)
    (hstep : physicalOperatorStepBound P J ell
      (univ : Finset (RepeatedBigPrimePatternIndex (ell := ell) probes r t))
      (repeatedBigPrimePatternCut probes r t) (fun _ => k) ≤ radius)
    (C : ℝ) (B : ℝ → ℝ)
    (hB : Integrable (fun v => ‖harmonicLogFourier v‖ * B v))
    (hpair : ∀ j ∈ positions.image (fun n => n.natAbs.log2), ∀ᵐ v : ℝ,
      ‖physicalMellinPairing V
        (univ : Finset (RepeatedBigPrimePatternIndex (ell := ell) probes r t))
        (repeatedBigPrimePatternCut probes r t) (1/2) (fun _ => -(a+b)) (fun _ => k)
        (physicalRootPrimeKernel P V probes r t hrt Q h ξ)
        (reachablePositions (physicalDyadicStarts j) radius)
        (physicalPositionMask positions (physicalDyadicSource j
          (fun n => physicalPhase (-a) n.natAbs * positiveInvariantEndpoint pool α β γ n)))
        (physicalPositionMask positions
          (fun n => physicalPhase b n.natAbs * positiveInvariantEndpoint pool α' β' γ' n))
        ((2 : ℝ)^j) Z (2*Real.pi*v)‖ ≤ (2 : ℝ)^j * (C * B v)) :
    ‖physicalSignedPositiveHarmonicResidual (ell := ell) P V probes r t hrt Q h ξ a b Z k
      pool α β γ α' β' γ'‖ ≤
        ((positions.image (fun n => n.natAbs.log2)).card : ℝ) * C *
          ∫ v : ℝ, ‖harmonicLogFourier v‖ * B v := by
  have hi : Integrable (fun v => ‖harmonicLogFourier v‖ * (C * B v)) := by
    apply (hB.const_mul C).congr
    exact Filter.Eventually.of_forall (fun v => by ring)
  have hp := physical_residual_local_envelope P V probes r t hrt Q h ξ a b Z k pool
    α β γ α' β' γ' hdis hprime hpool hV hZ positions hclosure radius hstep
    (fun _ v => C * B v) (fun _ _ => hi) hpair
  apply hp.trans_eq
  have he : (fun v : ℝ => ‖harmonicLogFourier v‖ * (C * B v)) =
      (fun v : ℝ => C * (‖harmonicLogFourier v‖ * B v)) := by funext v; ring
  simp only [he, integral_const_mul, sum_const, nsmul_eq_mul]
  ring
end Bounty
open MeasureTheory
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weighted_piecewise_mellin_properties
    {s : Set ℝ} (hs : MeasurableSet s) (w f g : ℝ → ℝ)
    (hf : IntegrableOn (fun v => w v * f v) s)
    (hg : IntegrableOn (fun v => w v * g v) sᶜ) :
    Integrable (fun v => w v * s.piecewise f g v) ∧
      (∫ v : ℝ, w v * s.piecewise f g v) =
        (∫ v in s, w v * f v) + ∫ v in sᶜ, w v * g v := by
  have he : (fun v => w v * s.piecewise f g v) =
      (fun v => s.indicator (fun x => w x * f x) v +
        sᶜ.indicator (fun x => w x * g x) v) := by
    funext v
    by_cases hv : v ∈ s <;> simp [Set.piecewise, hv]
  have hf' := hf.integrable_indicator hs
  have hg' := hg.integrable_indicator hs.compl
  rw [he]
  exact ⟨hf'.add hg', by rw [integral_add hf' hg', integral_indicator hs,
    integral_indicator hs.compl]⟩
end Bounty
open Finset MeasureTheory
open scoped Classical
namespace Bounty
end Bounty
end
