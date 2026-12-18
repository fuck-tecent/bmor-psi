import Conjectures.Erdos.P1057.Part032

universe u uA uE uF uG uJ uK uP uX uY v w z

section
section
open Finset Classical
namespace Bounty
section Full
variable {G : Type*} [Fintype G] {P : G → Type*} (n : ∀ g, P g → ℕ)
    {M : G → ℕ} (S : ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : SharedActiveLabels P S → Type*) (Δ D : ∀ c, A c → G → ℤ)
    (ω : ∀ c, A c → ℝ) (ρ : ℝ) (V : G → ℝ)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (sk : FullActiveEdgeSkeleton n S B A Δ D s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_active_edge_skeleton_abs_mass_nonneg :
    0 ≤ fullActiveEdgeSkeletonAbsMass n S B A Δ D ω ρ V s sk := by
  unfold fullActiveEdgeSkeletonAbsMass
  apply mul_nonneg (abs_nonneg _)
  split_ifs
  · exact prod_nonneg fun g _ => abs_nonneg _
  · exact le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_active_edge_skeleton_target_memory
    (fresh : FullActiveEdgeSamples n S B A Δ D s sk) :
    productTotalMemory (unrestrictedJointEventTarget n
      (Δ (productActiveMemorySplit S B s).1 sk.1)
      (D (productActiveMemorySplit S B s).1 sk.1) (fun g => (S g)ᶜ.card) B
      (productActiveMemorySplit S B s).2
      ((fullActiveEdgeSkeletonEquiv n S B A Δ D s).symm ⟨sk, fresh⟩).2) =
      ∑ g, unrestrictedSkeletonOutputCount (n g)
        (Δ (productActiveMemorySplit S B s).1 sk.1 g)
        (D (productActiveMemorySplit S B s).1 sk.1 g)
        (S g)ᶜ.card B ((productActiveMemorySplit S B s).2 g) (sk.2 g) := by
  apply sum_congr rfl
  intro g _
  exact unrestricted_bounded_skeleton_target_count _ _ _ _ _ _ _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_active_edge_skeleton_weight_factor (μ : ∀ g, P g → ℝ)
    (hμ : ∀ g p, 0 ≤ μ g p) (fresh : FullActiveEdgeSamples n S B A Δ D s sk) :
    |fullActiveEdgeEventWeight n S B A Δ D ω μ ρ V s
      ((fullActiveEdgeSkeletonEquiv n S B A Δ D s).symm ⟨sk, fresh⟩)| =
      fullActiveEdgeSkeletonAbsMass n S B A Δ D ω ρ V s sk *
        ∏ i : FullActiveEdgeSampleIndex n S B A Δ D s sk, μ i.1 (fresh i) := by
  unfold fullActiveEdgeEventWeight unrestrictedJointCutoffEventWeight
  change |ω (productActiveMemorySplit S B s).1 sk.1 *
    (if productTotalMemory (productActiveMemorySplit S B s).2 ≤ B ∧
      productTotalMemory (unrestrictedJointEventTarget n
        (Δ (productActiveMemorySplit S B s).1 sk.1)
        (D (productActiveMemorySplit S B s).1 sk.1) (fun g => (S g)ᶜ.card) B
        (productActiveMemorySplit S B s).2
        ((fullActiveEdgeSkeletonEquiv n S B A Δ D s).symm ⟨sk, fresh⟩).2) ≤ B then _ else 0)| = _
  rw [full_active_edge_skeleton_target_memory]
  unfold fullActiveEdgeSkeletonAbsMass
  dsimp only
  rw [abs_mul]
  split_ifs
  · rw [abs_prod, Fintype.prod_sigma]
    change |ω (productActiveMemorySplit S B s).1 sk.1| *
      (∏ g, |unrestrictedBoundedEventWeight (n g)
        (Δ (productActiveMemorySplit S B s).1 sk.1 g)
        (D (productActiveMemorySplit S B s).1 sk.1 g) (μ g) ρ (V g) (S g)ᶜ.card B
        ((productActiveMemorySplit S B s).2 g)
        ⟨(sk.2 g).1, (sk.2 g).2.1, (sk.2 g).2.2, fun j => fresh ⟨g, j⟩⟩|) = _
    simp_rw [unrestricted_bounded_event_fresh_factor]
    simp_rw [abs_mul, abs_of_nonneg (unrestrictedFreshWeight_nonneg _ _ (hμ _) _)]
    rw [prod_mul_distrib, mul_assoc]
    rfl
  · simp only [abs_zero, mul_zero, zero_mul]
end Full
end Bounty
end
section
namespace Bounty
section Mixed
variable {J K G : Type*} {P : G → Type*} (n : ∀ g, P g → ℕ)
    {M : G → ℕ} (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*)
    (Δ D : ∀ k c, A k c → G → ℤ)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullPermutationGhostBirthEquiv (j : J) :
    FullPermutationMixedEvent n S B A Δ D (some (.inl j)) s ≃
      (sk : CoupledGhostSkeleton M B s) × CoupledGhostSamples M B s sk :=
  Equiv.ulift.trans (coupledGhostSkeletonEquiv M B s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullPermutationEdgeBirthEquiv (k : K) :
    FullPermutationMixedEvent (J := J) n S B A Δ D (some (.inr k)) s ≃
      (sk : FullActiveEdgeSkeleton n (S k) B (A k) (Δ k) (D k) s) ×
        FullActiveEdgeSamples n (S k) B (A k) (Δ k) (D k) s sk :=
  fullActiveEdgeSkeletonEquiv n (S k) B (A k) (Δ k) (D k) s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_permutation_ghost_skeleton_target (j : J)
    (sk : CoupledGhostSkeleton M B s) (births : CoupledGhostSamples M B s sk) :
    fullPermutationMixedEventTarget n S B A Δ D (some (.inl j)) s
      ((fullPermutationGhostBirthEquiv n S B A Δ D s j).symm ⟨sk, births⟩) =
      coupledGhostJointEventTarget M B s ((coupledGhostSkeletonEquiv M B s).symm ⟨sk, births⟩) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_permutation_edge_skeleton_target (k : K)
    (sk : FullActiveEdgeSkeleton n (S k) B (A k) (Δ k) (D k) s)
    (fresh : FullActiveEdgeSamples n (S k) B (A k) (Δ k) (D k) s sk) :
    fullPermutationMixedEventTarget (J := J) n S B A Δ D (some (.inr k)) s
      ((fullPermutationEdgeBirthEquiv (J := J) n S B A Δ D s k).symm ⟨sk, fresh⟩) =
      fullActiveEdgeEventTarget n (S k) B (A k) (Δ k) (D k) s
        ((fullActiveEdgeSkeletonEquiv n (S k) B (A k) (Δ k) (D k) s).symm ⟨sk, fresh⟩) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_permutation_ghost_skeleton_weight [Fintype G] [DecidableEq G]
    (ω : ∀ k c, A k c → ℝ) (μ : ∀ g, P g → ℝ) (q : J → ℝ) (ρ : ℝ) (V : G → ℝ)
    (j : J) (sk : CoupledGhostSkeleton M B s) (births : CoupledGhostSamples M B s sk) :
    fullPermutationMixedEventWeight n S B A Δ D ω μ q ρ V (some (.inl j)) s
      ((fullPermutationGhostBirthEquiv n S B A Δ D s j).symm ⟨sk, births⟩) =
      coupledGhostJointEventWeight
        (fun g => physicalGhostRetention (n g) (q j) ρ)
        (fun g => physicalGhostTermination (n g) (q j) ρ)
        (fun g => physicalGhostBirth (n g) (q j) ρ (V g))
        (fun g => unrestrictedResidueWeight (μ g)) M B s
        ((coupledGhostSkeletonEquiv M B s).symm ⟨sk, births⟩) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_permutation_edge_skeleton_weight [Fintype G] [DecidableEq G]
    (ω : ∀ k c, A k c → ℝ) (μ : ∀ g, P g → ℝ) (q : J → ℝ) (ρ : ℝ) (V : G → ℝ)
    (k : K) (sk : FullActiveEdgeSkeleton n (S k) B (A k) (Δ k) (D k) s)
    (fresh : FullActiveEdgeSamples n (S k) B (A k) (Δ k) (D k) s sk) :
    fullPermutationMixedEventWeight n S B A Δ D ω μ q ρ V (some (.inr k)) s
      ((fullPermutationEdgeBirthEquiv (J := J) n S B A Δ D s k).symm ⟨sk, fresh⟩) =
      fullActiveEdgeEventWeight n (S k) B (A k) (Δ k) (D k) (ω k) μ ρ V s
        ((fullActiveEdgeSkeletonEquiv n (S k) B (A k) (Δ k) (D k) s).symm ⟨sk, fresh⟩) := rfl
end Mixed
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cleanPhysicalSlotChange {G : Type*} {J ell : ℕ}
    (C : G → Finset (Fin J)) : FullActiveSlotPermutations (fun _ : G => J + ell) :=
  fun g => (physicalFullSlotIndex (C g)).trans finSumFinEquiv
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_physical_slot_change_shared {G : Type*} {J ell : ℕ}
    (C : G → Finset (Fin J)) (g : G) (i : Fin (J + ell)) :
    cleanPhysicalSlotChange C g i ∈ cleanFullSharedSlots C g ↔
      i ∈ physicalFullSharedIndices (C g) := by
  change finSumFinEquiv (physicalFullSlotIndex (C g) i) ∈ cleanFullSharedSlots C g ↔ _
  simpa only [cleanFullSharedSlots, mem_map_equiv, Equiv.symm_apply_apply] using
    physical_full_slot_index_shared_iff (C g) i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_physical_repeated_encoding {G : Type*} {P : G → Finset ℕ}
    {Z : G → Type*} {J ell B : ℕ} (C : G → Finset (Fin J))
    (source : RepeatedBigLists P J ell) (q : ∀ g, BoundedOrderedTuple (Z g) B) :
    fullActivePermutation (cleanPhysicalSlotChange C)
      (fun g => (fun j => source g (finSumFinEquiv.symm j), q g)) =
      (fun g => (fun j => source g (physicalFullSlotIndex (C g) j), q g)) := by
  funext g
  apply Prod.ext
  · funext j
    change source g (finSumFinEquiv.symm (finSumFinEquiv
      (physicalFullSlotIndex (C g) j))) = _
    rw [Equiv.symm_apply_apply]
  · rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_full_memory_physical_encoding {G : Type*} {P : G → Finset ℕ}
    {J ell B : ℕ} (C : G → Finset (Fin J))
    (N : G → Fin (B + 1)) (p : FixedOrderedMemoryLabels P (fun g => (N g).val))
    (source : RepeatedBigLists P J ell) (r : FixedOrderedResidues p) :
    fullActivePermutation (cleanPhysicalSlotChange C) (cleanFullMemoryState N p source r) =
      (fun g => (fun j => source g (physicalFullSlotIndex (C g) j),
        (⟨N g, fun j => ⟨p g j, r g j⟩⟩ :
          BoundedOrderedTuple (UnrestrictedResidueParticle (fun q : P g => q.val)) B))) :=
  clean_physical_repeated_encoding C source _
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Physical
variable {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin N → Finset (Fin J)) (k : ℤ)
  (H : (g : Fin N) → Finset ↥(P g))
  (ω : ∀ _c : SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C g)), PhysicalAuxLabels P C → ℝ)
  (μ : (g : Fin N) → ↥(P g) → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_endpoint_birth_factor (L : PhysicalMarkLists P J ell)
    (q : (g : Fin N) → BoundedOrderedTuple
      (UnrestrictedResidueParticle (fun p : ↥(P g) => p.val)) B)
    (e : PhysicalFullEdgeEvent C k (physicalFullMemoryState C L q)) :
    physicalFullEndpointPhase C k L H q ω μ ρ V e =
      (if (∀ g i, (e.2 g).2.2.2 i ∉ H g) ∧
          (∀ g, Function.Injective (e.2 g).2.2.2) then 1 else 0) *
        physicalFullEndpointPhase C k L (fun _ => ∅) q ω μ ρ V e := by
  unfold physicalFullEndpointPhase
  by_cases hw : fullActiveEdgeEventWeight (fun g (p : ↥(P g)) => p.val)
      (fun g => physicalFullSharedIndices (ell := ell) (C g)) B
      (fun _ => PhysicalAuxLabels P C) (physicalFullEdgeDelta C k) (physicalFullEdgeD C)
      ω μ ρ V (physicalFullMemoryState C L q) e = 0
  · simp only [if_pos hw, mul_zero]
  · simp only [if_neg hw]
    calc
      _ = ∑ R : PhysicalMarkLists P J ell,
          (if (∀ g i, (e.2 g).2.2.2 i ∉ H g) ∧
              (∀ g, Function.Injective (e.2 g).2.2.2) then (1 : ℂ) else 0) *
            physicalFullEdgePhase C k L R (fun _ => ∅) q e :=
        sum_congr rfl (fun R _ => physical_full_edge_phase_birth_factor C k L R H q e)
      _ = _ := (mul_sum _ _ _).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_global_birth_factor (x : PhysicalFullBoundedState P J ell B)
    (e : PhysicalFullEdgeEvent C k x) :
    physicalFullGlobalEdgePhase C k H ω μ ρ V x e =
      (if (∀ g i, (e.2 g).2.2.2 i ∉ H g) ∧
          (∀ g, Function.Injective (e.2 g).2.2.2) then 1 else 0) *
        physicalFullGlobalEdgePhase C k (fun _ => ∅) ω μ ρ V x e := by
  have hencoded (L : PhysicalMarkLists P J ell)
      (q : (g : Fin N) → BoundedOrderedTuple
        (UnrestrictedResidueParticle (fun p : ↥(P g) => p.val)) B)
      (e : PhysicalFullEdgeEvent C k (physicalFullMemoryState C L q)) :
      physicalFullGlobalEdgePhase C k H ω μ ρ V (physicalFullMemoryState C L q) e =
        (if (∀ g i, (e.2 g).2.2.2 i ∉ H g) ∧
            (∀ g, Function.Injective (e.2 g).2.2.2) then 1 else 0) *
          physicalFullGlobalEdgePhase C k (fun _ => ∅) ω μ ρ V (physicalFullMemoryState C L q) e := by
    rw [physical_full_global_edge_phase_encode, physical_full_global_edge_phase_encode]
    exact physical_full_endpoint_birth_factor C k H ω μ ρ V L q e
  by_cases hx : FullActiveInjective x
  · have h := hencoded (physicalFullStateLabels C x hx) (fun g => (x g).2)
    rw [physical_full_state_encode_labels C x hx] at h
    exact h e
  · simp only [physicalFullGlobalEdgePhase, dif_neg hx, mul_zero]
end Physical
end Bounty
end
section
open Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_mass_normalization {P Q H A C K T : ℝ}
    (hP : 1 ≤ P) (hH : 0 ≤ H) (hC : 0 ≤ C) (hK : 0 < K) (hT : 0 < T)
    (hmicro : H ≤ C*Q) (hmass : K*T*P*Q ≤ A) :
    P*H ≤ (C/(K*T))*A ∧ H ≤ (C/(K*T))*A := by
  have hprod : P*Q ≤ A/(K*T) := by
    apply (le_div_iff₀ (mul_pos hK hT)).mpr
    nlinarith only [hmass]
  have hmain : P*H ≤ (C/(K*T))*A := by
    calc
      P*H ≤ P*(C*Q) := mul_le_mul_of_nonneg_left hmicro (by linarith)
      _ = C*(P*Q) := by ring
      _ ≤ C*(A/(K*T)) := mul_le_mul_of_nonneg_left hprod hC
      _ = _ := by ring
  exact ⟨hmain, (le_mul_of_one_le_left hH hP).trans hmain⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_micro_mass_normalization {c q : ℝ} {r : ℕ}
    (hc : 0 < c) (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcenter : (11/5 : ℝ)*(r : ℝ)*c = 1) (J : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∃ J0 : ℕ, J ≤ J0 ∧
      ∀ᶠ L : ℝ in atTop, ∀ jStar : ℕ, J0 < jStar →
        candidateOneMarkedHarmonicMass c L q * candidateMicroQHarmonicMass c L r jStar J ≤
          C*(L/Real.exp L)*candidateCoefficientWindowMass c L q r jStar ∧
        candidateMicroQHarmonicMass c L r jStar J ≤
          C*(L/Real.exp L)*candidateCoefficientWindowMass c L q r jStar := by
  obtain ⟨Cm, hCm, hmicro⟩ := exists_candidate_micro_Q_harmonic_comparison hc r J
  obtain ⟨Klo, Khi, hKlo, _, Jlo, hmass⟩ :=
    exists_candidate_coefficient_window_mass_comparison hc hr hq0 hq1 hcenter
  refine ⟨Cm/Klo, div_pos hCm hKlo, max J Jlo, le_max_left _ _, ?_⟩
  filter_upwards [hmicro, hmass, eventually_candidate_one_marked_mass_ge_one hc hq0 hq1.le,
    eventually_gt_atTop (0 : ℝ)] with L hm hmassL hP hL
  intro jStar hj
  have hjJ : J ≤ jStar := le_trans (le_max_left _ _) (Nat.le_of_lt hj)
  have hjlo : Jlo < jStar := lt_of_le_of_lt (le_max_right _ _) hj
  have h := harmonic_mass_normalization hP (candidate_micro_Q_harmonic_nonneg c L r jStar J)
    hCm.le hKlo (div_pos (Real.exp_pos _) hL) (hm jStar hjJ) (hmassL jStar hjlo).1
  have heq : Cm/(Klo*(Real.exp L/L)) = (Cm/Klo)*(L/Real.exp L) := by
    field_simp
  simpa only [heq] using h
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def dyadicPairIndices (S : Finset (ℕ × ℕ)) : Finset (ℕ × ℕ) :=
  S.image (fun v => (v.1.log2, v.2.log2))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def dyadicPairBucket (S : Finset (ℕ × ℕ)) (k : ℕ × ℕ) : Finset (ℕ × ℕ) :=
  S.filter (fun v => (v.1.log2, v.2.log2) = k)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_dyadic_pair_buckets (S : Finset (ℕ × ℕ)) (w : ℕ × ℕ → ℝ) :
    (∑ k ∈ dyadicPairIndices S, ∑ v ∈ dyadicPairBucket S k, w v) = ∑ v ∈ S, w v := by
  exact sum_fiberwise_of_maps_to (fun v hv => mem_image_of_mem _ hv) w
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadic_pair_index_log_bounds {L : ℝ} {v : ℕ × ℕ}
    (hm : 0 < v.1) (hn : 0 < v.2)
    (hlo : Real.exp L ≤ ((v.1*v.2 : ℕ) : ℝ))
    (hhi : ((v.1*v.2 : ℕ) : ℝ) ≤ 33*Real.exp L) :
    L/Real.log 2-2 < (v.1.log2 : ℝ)+(v.2.log2 : ℝ) ∧
      (v.1.log2 : ℝ)+(v.2.log2 : ℝ) ≤ (L+Real.log 33)/Real.log 2 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hmR : (0 : ℝ) < v.1 := Nat.cast_pos.mpr hm
  have hnR : (0 : ℝ) < v.2 := Nat.cast_pos.mpr hn
  have hmB := dyadic_log2_real_bounds hm
  have hnB := dyadic_log2_real_bounds hn
  have hloglo := Real.log_le_log (Real.exp_pos L) hlo
  have hloghi := Real.log_le_log (by positivity : (0 : ℝ) < ((v.1*v.2 : ℕ) : ℝ)) hhi
  simp only [Real.log_exp, Nat.cast_mul, Real.log_mul hmR.ne' hnR.ne'] at hloglo hloghi
  rw [Real.log_mul (by norm_num : (33 : ℝ) ≠ 0) (Real.exp_pos L).ne', Real.log_exp] at hloghi
  have hl := div_le_div_of_nonneg_right hloglo h2.le
  have hu := div_le_div_of_nonneg_right hloghi h2.le
  simp only [add_div] at hl hu ⊢
  constructor <;> linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadic_pair_second_diameter (S : Finset (ℕ × ℕ)) {L : ℝ}
    (hS : ∀ v ∈ S, 0 < v.1 ∧ 0 < v.2 ∧ Real.exp L ≤ ((v.1*v.2 : ℕ) : ℝ) ∧
      ((v.1*v.2 : ℕ) : ℝ) ≤ 33*Real.exp L)
    {k l : ℕ × ℕ} (hk : k ∈ dyadicPairIndices S) (hl : l ∈ dyadicPairIndices S)
    (hfirst : k.1 = l.1) : k.2 ≤ l.2+8 := by
  obtain ⟨v, hv, rfl⟩ := mem_image.mp hk
  obtain ⟨w, hw, rfl⟩ := mem_image.mp hl
  obtain ⟨hv1, hv2, hvlo, hvhi⟩ := hS v hv
  obtain ⟨hw1, hw2, hwlo, hwhi⟩ := hS w hw
  have hV := dyadic_pair_index_log_bounds hv1 hv2 hvlo hvhi
  have hW := dyadic_pair_index_log_bounds hw1 hw2 hwlo hwhi
  have hlog33 : Real.log 33 < 6*Real.log 2 := by
    have h := Real.log_lt_log (by norm_num : (0 : ℝ) < 33) (by norm_num : (33 : ℝ) < 2^6)
    rw [Real.log_pow] at h
    norm_num at h ⊢
    exact h
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hquot : Real.log 33/Real.log 2 < 6 := (div_lt_iff₀ h2).mpr hlog33
  simp only [add_div] at hV hW
  change v.1.log2 = w.1.log2 at hfirst
  rw [hfirst] at hV
  have hR : (v.2.log2 : ℝ) ≤ (w.2.log2 : ℝ)+8 := by linarith
  exact_mod_cast hR
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded_ghost_length_row_le {P Z : Type*} [Fintype Z]
    (A D C ν : Z → ℝ) (v : ℝ) (hA : ∀ z, 0 ≤ A z) (hν : ∀ z, 0 ≤ ν z)
    (hv : 0 ≤ v) (hdamp : ∀ z, A z * v + |D z| ≤ v)
    (t B : ℕ) (s : BoundedOrderedState P Z t B) :
    (∑ e : BoundedGhostEvent t B s, |boundedGhostEventWeight A D C ν t B s e| *
      v ^ (boundedGhostEventTarget t B s e).2.1.val) ≤
      Real.exp ((∑ z, |C z| * ν z) * v) * v ^ s.2.1.val := by
  have hmass : 0 ≤ ∑ z, |C z| * ν z :=
    sum_nonneg fun z _ => mul_nonneg (abs_nonneg _) (hν z)
  calc
    _ ≤ ∑ b : Fin (B + 1), ∑ r : Finset (Fin s.2.1.val), ∑ births : Fin b.val → Z,
      (((∏ i ∈ r, A (s.2.2 i)) * (∏ i ∈ univ \ r, |D (s.2.2 i)|)) *
        (∏ i, |C (births i)| * ν (births i)) / (b.val.factorial : ℝ)) * v ^ (r.card + b.val) := by
          simp only [Fintype.sum_sigma, Fintype.sum_prod_type]
          apply sum_le_sum
          intro b _
          apply sum_le_sum
          intro r _
          apply sum_le_sum
          intro births _
          rw [boundedGhostEventWeight_abs A D C ν hA hν]
          by_cases h : r.card + b.val ≤ B
          · simp only [boundedGhostEventWeight, h, if_true,
              bounded_ghost_target_count, boundedGhostSkeletonOutputCount]
            exact le_rfl
          · simp only [boundedGhostEventWeight, h, if_false, zero_mul]
            exact mul_nonneg (div_nonneg
              (mul_nonneg (mul_nonneg (prod_nonneg fun i _ => hA _)
                (prod_nonneg fun i _ => abs_nonneg _))
                (prod_nonneg fun i _ => mul_nonneg (abs_nonneg _) (hν _)))
              (Nat.cast_nonneg _)) (pow_nonneg hv _)
    _ = (∏ i, (A (s.2.2 i) * v + |D (s.2.2 i)|)) *
        ∑ b ∈ range (B + 1), ((∑ z, |C z| * ν z) * v) ^ b / (b.factorial : ℝ) :=
      ghost_uncut_length_sum A D C ν v t B s
    _ ≤ (∏ i, (A (s.2.2 i) * v + |D (s.2.2 i)|)) *
        Real.exp ((∑ z, |C z| * ν z) * v) :=
      mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg (mul_nonneg hmass hv) _)
        (prod_nonneg fun i _ => add_nonneg (mul_nonneg (hA _) hv) (abs_nonneg _))
    _ ≤ v ^ s.2.1.val * Real.exp ((∑ z, |C z| * ν z) * v) := by
      apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
      rw [← Fin.prod_const]
      exact prod_le_prod₀ (fun i _ => add_nonneg (mul_nonneg (hA _) hv) (abs_nonneg _))
        (fun i _ => hdamp _)
    _ = _ := mul_comm _ _
end Bounty
end
section
namespace Bounty
section Paths
variable {K X O : Type*} (E : K → X → Type*) (target : ∀ k x, E k x → X)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_event_local_phase_supported_invariant
    (phase : ∀ k x, E k x → ℂ) (Q : X → Prop)
    (hstep : ∀ k x e, Q x → phase k x e ≠ 0 → Q (target k x e))
    (steps : List K) (x : X) (p : FiniteEventPath E target steps x)
    (hx : Q x) (hp : finiteEventLocalPhase E target phase steps x p ≠ 0)
    (i : Fin steps.length) :
    Q (finiteEventPathOccurrence E target steps x p i).1 ∧
      Q (target (steps.get i) (finiteEventPathOccurrence E target steps x p i).1
        (finiteEventPathOccurrence E target steps x p i).2) := by
  induction steps generalizing x with
  | nil => exact Fin.elim0 i
  | cons k steps ih =>
    rcases p with ⟨e, p⟩
    have hboth := mul_ne_zero_iff.mp hp
    have hnext := hstep k x e hx hboth.1
    refine Fin.cases ?_ (fun j => ?_) i
    · exact ⟨hx, hnext⟩
    · exact ih (target k x e) p hnext hboth.2 j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_event_occurrence_source_after
    (steps : List K) (x : X) (p : FiniteEventPath E target steps x)
    (i : ℕ) (hi : i + 1 < steps.length) :
    (finiteEventPathOccurrence E target steps x p ⟨i + 1, hi⟩).1 =
      target (steps.get ⟨i, by omega⟩)
        (finiteEventPathOccurrence E target steps x p ⟨i, by omega⟩).1
        (finiteEventPathOccurrence E target steps x p ⟨i, by omega⟩).2 := by
  induction steps generalizing x i with
  | nil => simp only [List.length_nil] at hi; omega
  | cons k steps ih =>
    rcases p with ⟨e, p⟩
    cases i with
    | zero =>
      cases steps with
      | nil => simp only [List.length_cons, List.length_nil] at hi; omega
      | cons l steps => rfl
    | succ i => exact ih (target k x e) p i (by simp only [List.length_cons] at hi; omega)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_event_observations_get
    (observe : ∀ k x, E k x → O)
    (steps : List K) (x : X) (p : FiniteEventPath E target steps x)
    (i : ℕ) (hi : i < steps.length) :
    (finiteEventPathObservations E target observe steps x p).get
      ⟨i, by rw [finite_event_path_observations_length]; exact hi⟩ =
      observe (steps.get ⟨i, hi⟩)
        (finiteEventPathOccurrence E target steps x p ⟨i, hi⟩).1
        (finiteEventPathOccurrence E target steps x p ⟨i, hi⟩).2 := by
  induction steps generalizing x i with
  | nil => simp only [List.length_nil] at hi; omega
  | cons k steps ih =>
    rcases p with ⟨e, p⟩
    cases i with
    | zero => rfl
    | succ i => exact ih (target k x e) p i (by simp only [List.length_cons] at hi; omega)
end Paths
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def cleanInitialBirthAllowed {G : Type*} {P : G → Finset ℕ} {J ell : ℕ}
    (F : ∀ g, Finset (P g)) (C : G → Finset (Fin J))
    (target : RepeatedBigLists P J ell) : Prop :=
  ∀ g (s : PhysicalSlots J ell), repeatedBigUnshared C g s → target g s ∉ F g
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cleanInitialBirthKernel {G : Type*} {P : G → Finset ℕ} {J ell : ℕ}
    (F : ∀ g, Finset (P g)) (C : G → Finset (Fin J))
    (K : RepeatedBigLists P J ell → RepeatedBigLists P J ell → PhysicalAuxLabels P C → ℂ)
    (source target : RepeatedBigLists P J ell) (aux : PhysicalAuxLabels P C) : ℂ :=
  if cleanInitialBirthAllowed F C target then K source target aux else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_initial_birth_allowed_fill {G : Type*} {P : G → Finset ℕ} {J ell : ℕ}
    (F : ∀ g, Finset (P g)) (C : G → Finset (Fin J))
    (source : RepeatedBigLists P J ell)
    (fresh : ∀ g, Fin (cleanFullSharedSlots (ell := ell) C g)ᶜ.card → P g) :
    cleanInitialBirthAllowed F C (repeatedBigFill C source (cleanFullFreshEquiv P C fresh)) ↔
      ∀ g i, fresh g i ∉ F g := by
  constructor
  · intro h g i
    have hi := h g (cleanFullUnsharedIndex C g i).val (cleanFullUnsharedIndex C g i).property
    simpa only [repeated_big_fill_unshared, cleanFullFreshEquiv_apply_index] using hi
  · intro h g s hs
    simp only [repeatedBigFill, dif_pos hs]
    obtain ⟨i, hi⟩ := (cleanFullUnsharedIndex C g).surjective ⟨s, hs⟩
    rw [← hi, cleanFullFreshEquiv_apply_index]
    exact h g i
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev birthLabelsAnchored {n : ℕ} {α : Type*} (anchor : Fin n → Option α) (a : Fin n → α) : Prop :=
  ∀ i p, anchor i = some p → a i = p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem labeled_anchored_birth_forest_sum_le {n : ℕ}
    (Z : Fin n → Type*) [∀ i, Fintype (Z i)]
    {α : Type*} [Fintype α] [DecidableEq α]
    (label : ∀ i, Z i → α) (w : ∀ i, Z i → ℝ)
    (code : BirthForestCode n) (anchor : Fin n → Option α)
    (M ε : Fin n → ℝ) (hM : ∀ i, 0 ≤ M i) (hε : ∀ i, 0 ≤ ε i)
    (hw : ∀ i z, 0 ≤ w i z) (hsum : ∀ i, ∑ z, w i z ≤ M i)
    (hatom : ∀ i a, finiteLabelMass (label i) (w i) a ≤ ε i) :
    (∑ f : ∀ i, Z i,
      if birthForestEqualValues code (fun i => label i (f i)) ∧
          birthLabelsAnchored anchor (fun i => label i (f i)) then
        ∏ i, w i (f i) else 0) ≤
      ∏ i, match code i with
        | some _ => ε i
        | none => match anchor i with | none => M i | some _ => ε i := by
  let wa : ∀ i, Z i → ℝ := fun i z =>
    if ∀ p, anchor i = some p → label i z = p then w i z else 0
  let Ma : Fin n → ℝ := fun i => match anchor i with | none => M i | some _ => ε i
  have hwa : ∀ i z, 0 ≤ wa i z := by
    intro i z
    dsimp [wa]
    split_ifs <;> simp_all
  have hMa : ∀ i, 0 ≤ Ma i := by
    intro i
    dsimp [Ma]
    cases anchor i <;> simp only [hM, hε]
  have hsa : ∀ i, ∑ z, wa i z ≤ Ma i := by
    intro i
    cases ha : anchor i with
    | none => simpa [wa, Ma, ha] using hsum i
    | some p =>
      simpa only [wa, Ma, ha, Option.some.injEq, forall_eq', finiteLabelMass] using hatom i p
  have haa : ∀ i a, finiteLabelMass (label i) (wa i) a ≤ ε i := by
    intro i a
    apply le_trans _ (hatom i a)
    apply sum_le_sum
    intro z _
    dsimp [wa]
    split_ifs <;> simp_all
  have hb := labeled_birth_forest_sum_le Z label wa code Ma ε hMa hε hwa hsa haa
  have he (f : ∀ i, Z i) :
      (if birthForestEqualValues code (fun i => label i (f i)) then
        ∏ i, wa i (f i) else 0) =
      if birthForestEqualValues code (fun i => label i (f i)) ∧
          birthLabelsAnchored anchor (fun i => label i (f i)) then
        ∏ i, w i (f i) else 0 := by
    have hp : (∏ i, wa i (f i)) =
        if birthLabelsAnchored anchor (fun i => label i (f i)) then ∏ i, w i (f i) else 0 := by
      dsimp only [wa]
      rw [prod_ite_zero]
      simp only [mem_univ, forall_const, birthLabelsAnchored]
    rw [hp]
    split_ifs <;> simp_all
  simp_rw [he] at hb
  apply le_trans hb
  apply le_of_eq
  apply prod_congr rfl
  intro i _
  cases code i <;> rfl
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finiteLabelMass_tagged_prime_le {G : Type*} {P : G → Type*}
    [DecidableEq (Sigma P)] (g : G) [Fintype (P g)]
    (μ : P g → ℝ) {η : ℝ} (hη : 0 ≤ η) (hμ : ∀ p, μ p ≤ η) (a : Sigma P) :
    finiteLabelMass (fun p : P g => (⟨g, p⟩ : Sigma P)) μ a ≤ η := by
  rcases a with ⟨h, p⟩
  by_cases he : g = h
  · subst h
    unfold finiteLabelMass
    simpa only [Sigma.mk.inj_iff, heq_eq_eq, true_and, sum_ite_eq', mem_univ, ite_true] using hμ p
  · have hn (q : P g) : (⟨g, q⟩ : Sigma P) ≠ ⟨h, p⟩ := by
      intro hq
      exact he (congrArg Sigma.fst hq)
    simpa only [finiteLabelMass, hn, if_false, sum_const_zero] using hη
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finiteLabelMass_tagged_ghost_le {G : Type*} {P : G → Type*}
    [DecidableEq (Sigma P)] (g : G) [Fintype (P g)] (n : P g → ℕ)
    [∀ p, NeZero (n p)] (μ : P g → ℝ) (q ρ V : ℝ)
    {η : ℝ} (hη : 0 ≤ η) (hμ : ∀ p, μ p ≤ η) (a : Sigma P) :
    finiteLabelMass (fun z : UnrestrictedResidueParticle n => (⟨g, z.1⟩ : Sigma P))
      (physicalGhostBirthAtom n μ q ρ V) a ≤ |(1 - q) * V / ρ| * η := by
  rcases a with ⟨h, p⟩
  by_cases he : g = h
  · subst h
    unfold finiteLabelMass
    have heq : (∑ z : UnrestrictedResidueParticle n,
        if (⟨g, z.1⟩ : Sigma P) = ⟨g, p⟩ then physicalGhostBirthAtom n μ q ρ V z else 0) =
        ∑ z : UnrestrictedResidueParticle n,
          if z.1 = p then physicalGhostBirthAtom n μ q ρ V z else 0 := by
      apply sum_congr rfl
      intro z _
      simp only [Sigma.mk.inj_iff, heq_eq_eq, true_and]
    rw [heq, physical_ghost_birth_atom_prime_sum]
    exact mul_le_mul_of_nonneg_left (hμ p) (abs_nonneg _)
  · have hn (z : UnrestrictedResidueParticle n) : (⟨g, z.1⟩ : Sigma P) ≠ ⟨h, p⟩ := by
      intro hz
      exact he (congrArg Sigma.fst hz)
    simpa only [finiteLabelMass, hn, if_false, sum_const_zero] using
      mul_nonneg (abs_nonneg ((1 - q) * V / ρ)) hη
end Bounty
end
section
open Finset Classical
namespace Bounty
section Edge
variable {P : Type*} [Fintype P] (n : P → ℕ) [∀ p, NeZero (n p)]
    (Δ D : ℤ) {t B : ℕ}
    (s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B)
    (τ : Equiv.Perm (Fin s.2.1.val))
    (e : UnrestrictedBoundedEvent n Δ D t B s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded_edge_reindex_test {K : Type*} [Zero K]
    (f : BoundedOrderedState P (UnrestrictedResidueParticle n) t B → K)
    (hf : BoundedOrderedSymmetric f) :
    f (unrestrictedBoundedEventTarget n Δ D t B (boundedGhostMemoryPermute s τ)
      (boundedEdgeMemoryReindex n Δ D s τ e)) =
      f (unrestrictedBoundedEventTarget n Δ D t B s e) := by
  let out := unrestrictedEdgeMemory s.2.2 (unrestrictedResidueTransport n Δ)
    (unrestrictedStoredTuple s.1 (unrestrictedResidueSeed n) e.1) e.2.2.1
  let out' := unrestrictedEdgeMemory (s.2.2 ∘ τ) (unrestrictedResidueTransport n Δ)
    (unrestrictedStoredTuple s.1 (unrestrictedResidueSeed n) e.1)
    (residuePromotionReindex n Δ D s.2.2 τ e.2.2.1)
  have hl : out'.1 = out.1 := by simp only [out, out', unrestrictedEdgeMemory_length]
  have hext := symmetric_tuple_equal_on_occupancy
    (boundedOrderedZeroExtension f
      (unrestrictedEdgeTarget s.2.2 Sigma.fst e.2.1 e.2.2.1 e.2.2.2))
    ((boundedOrderedZeroExtension_symmetric_iff f).mpr hf _) out' out
    (residue_promotion_reindex_memory n Δ D s.2.2 τ e.2.2.1 _)
  rw [boundedEdgeMemoryReindex_apply]
  change f (if h : out'.1 ≤ B then
    (unrestrictedEdgeTarget (s.2.2 ∘ τ) Sigma.fst e.2.1
      (residuePromotionReindex n Δ D s.2.2 τ e.2.2.1) e.2.2.2,
      ⟨⟨out'.1, Nat.lt_succ_of_le h⟩, out'.2⟩) else boundedGhostMemoryPermute s τ) =
    f (if h : out.1 ≤ B then
    (unrestrictedEdgeTarget s.2.2 Sigma.fst e.2.1 e.2.2.1 e.2.2.2,
      ⟨⟨out.1, Nat.lt_succ_of_le h⟩, out.2⟩) else s)
  rw [residue_promotion_reindex_target]
  by_cases h : out.1 ≤ B
  · simpa only [boundedOrderedZeroExtension, hl, h, dif_pos] using hext
  · simp only [hl, h]
    exact hf s.1 s.2.1 s.2.2 τ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded_edge_reindex_length :
    (unrestrictedBoundedEventTarget n Δ D t B (boundedGhostMemoryPermute s τ)
      (boundedEdgeMemoryReindex n Δ D s τ e)).2.1 =
      (unrestrictedBoundedEventTarget n Δ D t B s e).2.1 := by
  apply Fin.ext
  exact bounded_edge_reindex_test n Δ D s τ e (fun x => x.2.1.val) (by intro active N q σ; rfl)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded_edge_reindex_active :
    (unrestrictedBoundedEventTarget n Δ D t B (boundedGhostMemoryPermute s τ)
      (boundedEdgeMemoryReindex n Δ D s τ e)).1 =
      (unrestrictedBoundedEventTarget n Δ D t B s e).1 := by
  have h := bounded_edge_reindex_test n Δ D s τ e
    (fun x => if x.1 = (unrestrictedBoundedEventTarget n Δ D t B s e).1
      then (1 : ℂ) else 0) (by intro active N q σ; rfl)
  by_contra hne
  simp only [hne, if_false, if_true, zero_ne_one] at h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded_edge_reindex_weight (μ : P → ℝ) (ρ V : ℝ) :
    unrestrictedBoundedEventWeight n Δ D μ ρ V t B (boundedGhostMemoryPermute s τ)
      (boundedEdgeMemoryReindex n Δ D s τ e) =
      unrestrictedBoundedEventWeight n Δ D μ ρ V t B s e := by
  have hc : orderedPredicateCount
      (unrestrictedEdgeMemory (s.2.2 ∘ τ) (unrestrictedResidueTransport n Δ)
        (unrestrictedStoredTuple s.1 (unrestrictedResidueSeed n) e.1)
        (residuePromotionReindex n Δ D s.2.2 τ e.2.2.1)) unrestrictedResidueHit =
      orderedPredicateCount
      (unrestrictedEdgeMemory s.2.2 (unrestrictedResidueTransport n Δ)
        (unrestrictedStoredTuple s.1 (unrestrictedResidueSeed n) e.1) e.2.2.1)
          unrestrictedResidueHit := by
    apply symmetric_tuple_equal_on_occupancy
      (fun q : FiniteOrderedTuple (UnrestrictedResidueParticle n) =>
        orderedPredicateCount q unrestrictedResidueHit)
      (fun _ q σ => orderedPredicateCount_permutation q unrestrictedResidueHit σ)
    exact residue_promotion_reindex_memory n Δ D s.2.2 τ e.2.2.1 _
  rw [boundedEdgeMemoryReindex_apply]
  simp only [unrestrictedBoundedEventWeight, boundedGhostMemoryPermute,
    unrestrictedEdgeOutput, unrestrictedEdgeMemory_length]
  split_ifs
  · simp only [unrestrictedEdgeEventMass, unrestrictedEdgeOutput,
      orderedPredicateCount_permutation, hc]
  · rfl
end Edge
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded_ghost_reindex_length {P Z : Type*} {t B : ℕ}
    (s : BoundedOrderedState P Z t B) (τ : Equiv.Perm (Fin s.2.1.val))
    (e : BoundedGhostEvent t B s) :
    (boundedGhostEventTarget t B (boundedGhostMemoryPermute s τ)
      (boundedGhostEventPermEquiv s τ e)).2.1 =
      (boundedGhostEventTarget t B s e).2.1 := by
  rw [boundedGhostEventPermEquiv_apply]
  by_cases h : e.2.1.card + e.1.val ≤ B
  · simp [boundedGhostEventTarget, boundedGhostMemoryPermute, retainedBirthTuple, h]
  · simp [boundedGhostEventTarget, boundedGhostMemoryPermute, retainedBirthTuple, h]
section Joint
variable {G : Type*} [Fintype G] [DecidableEq G]
    {P Z : G → Type*} [∀ g, Fintype (Z g)] [∀ g, DecidableEq (Z g)]
    (t : G → ℕ) (B : ℕ) (s : ProductBoundedOrderedState P Z t B)
    (τ : ∀ g, Equiv.Perm (Fin (s g).2.1.val))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def jointGhostMemoryReindex : CoupledGhostEvent t B s ≃
    CoupledGhostEvent t B (productMemoryReindex s τ) :=
  Equiv.piCongrRight fun g => boundedGhostEventPermEquiv (s g) (τ g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem joint_ghost_reindex_test (e : CoupledGhostEvent t B s)
    (f : ProductBoundedOrderedState P Z t B → ℂ) (hf : ProductMemorySymmetric f) :
    f (coupledGhostJointEventTarget t B (productMemoryReindex s τ)
      (jointGhostMemoryReindex t B s τ e)) = f (coupledGhostJointEventTarget t B s e) := by
  apply product_memory_test_congr f hf
  intro g h hh
  exact bounded_ghost_event_perm_test (s g) (τ g) (e g) h hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [DecidableEq G] [∀ g, Fintype (Z g)] [∀ g, DecidableEq (Z g)] in
theorem joint_ghost_reindex_total (e : CoupledGhostEvent t B s) :
    productTotalMemory (coupledGhostJointEventTarget t B (productMemoryReindex s τ)
      (jointGhostMemoryReindex t B s τ e)) = productTotalMemory (coupledGhostJointEventTarget t B s e) := by
  apply sum_congr rfl
  intro g _
  exact congrArg Fin.val (bounded_ghost_reindex_length (s g) (τ g) (e g))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [DecidableEq G] [∀ g, Fintype (Z g)] [∀ g, DecidableEq (Z g)] in
theorem joint_ghost_reindex_weight (A D C ν : ∀ g, Z g → ℝ)
    (e : CoupledGhostEvent t B s) :
    coupledGhostJointEventWeight A D C ν t B (productMemoryReindex s τ)
      (jointGhostMemoryReindex t B s τ e) = coupledGhostJointEventWeight A D C ν t B s e := by
  unfold coupledGhostJointEventWeight
  rw [joint_ghost_reindex_total]
  have hs : productTotalMemory (productMemoryReindex s τ) = productTotalMemory s := rfl
  rw [hs]
  split_ifs
  · apply prod_congr rfl
    intro g _
    exact bounded_ghost_event_perm_weight (A g) (D g) (C g) (ν g) (s g) (τ g) (e g)
  · rfl
end Joint
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_weighted_norm_eq_aimeBeyond_energy {X R : Type*} [Fintype X] [Fintype R]
    (w : X → ℝ) (f : X → R → ℂ) :
    cleanWeightedNorm w f = Real.sqrt (∑ r, finiteWeightedEnergy w (fun x => f x r)) := by
  unfold cleanWeightedNorm finiteWeightedEnergy
  congr 1
  simp only [mul_sum]
  exact sum_comm
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section
variable {G : Type*} [Fintype G] [DecidableEq G]
  {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ)
  {M : G → ℕ} (S : ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : SharedActiveLabels P S → Type*) [∀ c, Fintype (A c)]
  (Δ D : ∀ c, A c → G → ℤ)
  (ω : ∀ c, A c → ℝ) (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
end
end Bounty
end
section
open Finset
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
variable
  (hlist : ∀ j : Fin n, physicalListAdmissible (C j) (aux j)
    (physicalPermuteLabels (σ j) (L j.castSucc))
    (physicalPermuteLabels (τ j) (L j.succ)))
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
  (hk : ∀ j : Fin n, ∀ g s, ¬ ((L j.castSucc g s).val : ℤ) ∣ k j)
  (β : (g : Fin N) → ↥(P g) → ℝ) (η : Fin N → Fin (n + 1) → ℝ)
  (V ρ : Fin N → ℝ) (hV : ∀ g, V g ≠ 0) (cap : ℕ)
variable [∀ g, ∀ p : ↥(P g), NeZero p.val]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hstep in
theorem physical_joint_adjacent_kernel_to_real (i : ℕ) (hi : i < 2 * n + 1)
    (z w : (g : Fin N) → (p : ↥(P g)) → GhostPhaseState (ZMod p.val)) :
    globalBirthJointKernel
      (physicalJointAdjacentStep C aux k L a σ τ hcompat hlist hP hdis hk β η V ρ hV cap i)
      cap z w =
    ((finiteAlternatingKernel (physicalJointCappedVisitKernel L β η ρ cap)
      (physicalJointCappedMovingEdgeKernel L a β V ρ cap) i
      (globalBirthFlattenPhase z) (globalBirthFlattenPhase w) : ℝ) : ℂ) := by
  have hg (g : Fin N) := physical_adjacent_atomic_kernel_to_real
    C aux k L a σ τ hstep hcompat hlist hP hdis g (fun j => hk j g)
    (β g) (η g) (V g) (ρ g) (hV g) cap i hi (z g) (w g)
  calc
    _ = ((if (∑ g, (ghostPhasePendingSupport (z g)).card) ≤ cap then
          ∏ g, finiteAlternatingKernel (physicalResidueCappedVisitKernel L g (β g) (η g) (ρ g) cap)
            (physicalResidueCappedMovingEdgeKernel L a g (β g) (V g) (ρ g) cap) i (z g) (w g)
        else 0 : ℝ) : ℂ) := by
      unfold globalBirthJointKernel
      change (if _ then ∏ g, globalBirthRawStepKernel
        (physicalGroupAdjacentFiniteStep C aux k L a σ τ hcompat hlist hP hdis
          g (fun j => hk j g) (β g) (η g) (V g) (ρ g) (hV g) cap i) (z g) (w g) else 0) = _
      simp_rw [hg]
      simp only [globalBirthJointPending]
      split_ifs <;> simp only [Complex.ofReal_prod, Complex.ofReal_zero]
    _ = _ := by
      apply congrArg (fun r : ℝ => (r : ℂ))
      by_cases he : i % 2 = 0
      · simp only [finiteAlternatingKernel, he, ite_true]
        exact ghost_phase_grouped_capped_visit _ _ _ _ _ cap z w
      · simp only [finiteAlternatingKernel, he, ite_false]
        exact ghost_phase_grouped_capped_moving_edge _ _ _ _ _ _ _ cap z w
end ResiduePath
end Bounty
end
section
open Finset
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hstep in
theorem physical_joint_adjacent_edge_literal_tensor (j : Fin n)
    (F : GlobalBirthJointState (fun g (p : ↥(P g)) => ZMod p.val) → ℂ)
    (s : GlobalBirthJointState (fun g (p : ↥(P g)) => ZMod p.val)) :
    globalBirthJointCutRawRow
      (physicalJointAdjacentStep C aux k L a σ τ hcompat hlist hP hdis hk β η V
        (fun _ => ρ) hV B (2 * j.val + 1)) B B F s =
    jointRawTensorCutoff B
      (physicalFullEdgeRawRow (B := B) (C j) (k j)
        (physicalPermuteLabels (σ j) (L j.castSucc))
        (physicalPermuteLabels (τ j) (L j.succ)) β ρ V (aux j)) F s := by
  have hr :
      (fun g (K : GlobalBirthHistoryState (fun p : ↥(P g) => ZMod p.val) → ℂ)
        (u : GlobalBirthHistoryState (fun p : ↥(P g) => ZMod p.val)) =>
        globalBirthRawStepRow
          (physicalJointAdjacentStep C aux k L a σ τ hcompat hlist hP hdis hk β η V
            (fun _ => ρ) hV B (2 * j.val + 1) g) (fun H q => K (H, q)) u.1 u.2) =
      physicalFullEdgeRawRow (B := B) (C j) (k j)
        (physicalPermuteLabels (σ j) (L j.castSucc))
        (physicalPermuteLabels (τ j) (L j.succ)) β ρ V (aux j) := by
    funext g K u
    exact (by
      have h := physical_group_adjacent_finite_edge_row C aux k L a σ τ hstep hcompat
        hlist hP hdis g (fun j => hk j g) (β g) (η g) (V g) ρ (hV g) B j
        (fun H q => K (H, q)) u.1 u.2
      have hδ := physical_group_phase_delta_as_integer_step (P := P)
        (a j.castSucc) (a j.succ) (k j)
        (physicalD (C j) (physicalPermuteLabels (σ j) (L j.castSucc)) (aux j) : ℤ) (hstep j) g
      simp only [hδ] at h
      convert h using 1 <;> rfl
    )
  unfold globalBirthJointCutRawRow globalBirthJointRawRow jointRawTensorCutoff
  rw [hr]
end ResiduePath
end Bounty
end
section
open Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteEmbeddedOrder {I : Type*} [Fintype I] {N : ℕ}
    (f : I ↪ Fin N) : Fin (Fintype.card I) ≃ I :=
  (Fintype.orderIsoFinOfCardEq (Set.range f)
    (Fintype.card_congr (Equiv.ofInjective f f.injective).symm)).toEquiv.trans
      (Equiv.ofInjective f f.injective).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_embedded_order_strictMono {I : Type*} [Fintype I] {N : ℕ}
    (f : I ↪ Fin N) : StrictMono (fun j => f (finiteEmbeddedOrder f j)) := by
  let e := Equiv.ofInjective f f.injective
  have he (x : Set.range f) : f (e.symm x) = x.val := by
    exact congrArg Subtype.val (e.apply_symm_apply x)
  intro i j hij
  dsimp [finiteEmbeddedOrder]
  rw [he, he]
  exact (Fintype.orderIsoFinOfCardEq (Set.range f) (Fintype.card_congr e.symm)).strictMono hij
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem buchstab_cofactors_as_rough_band {U V z : ℝ} (hU : 1 ≤ U) (hV : 0 ≤ V)
    {p : ℕ} (hp : p.Prime) (hpz : z < (p : ℝ)) :
    buchstabCompositeCofactors (roughBand U V z) ⌊V⌋₊ p =
      (roughBand 1 V z).filter (fun m => p ≤ m.minFac ∧ U < ((p*m : ℕ) : ℝ) ∧ ((p*m : ℕ) : ℝ) ≤ V) := by
  classical
  ext m
  constructor
  · intro hm
    obtain ⟨hmI, hmS, hmorder⟩ := mem_filter.mp hm
    have hpm : p ≤ m := (mem_Icc.mp hmI).1
    have hm0 : m ≠ 0 := (hp.pos.trans_le hpm).ne'
    have hm1 : m ≠ 1 := by have := hp.two_le.trans hpm; omega
    have hmrough : ∀ q ∈ m.primeFactors, z < (q : ℝ) := by
      intro q hq
      apply (mem_filter.mp hmS).2 q
      exact Nat.mem_primeFactors.mpr ⟨Nat.prime_of_mem_primeFactors hq,
        (Nat.dvd_of_mem_primeFactors hq).trans (dvd_mul_left m p),
        Nat.mul_ne_zero hp.ne_zero hm0⟩
    have hmR : m ∈ roughBand 1 V z := mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨by simpa only [Nat.floor_one] using (show 1 < m by have := hp.two_le.trans hpm; omega),
        (mem_Icc.mp hmI).2⟩, hmrough⟩
    have hmin : p ≤ m.minFac := hmorder m.minFac
      (Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime hm1, Nat.minFac_dvd m, hm0⟩)
    exact mem_filter.mpr ⟨hmR, hmin,
      Nat.lt_of_floor_lt (mem_Ioc.mp (mem_filter.mp hmS).1).1,
      (Nat.cast_le.mpr (mem_Ioc.mp (mem_filter.mp hmS).1).2).trans (Nat.floor_le hV)⟩
  · intro hm
    obtain ⟨hmR, hmin, hprodlo, hprodhi⟩ := mem_filter.mp hm
    have hm0 : m ≠ 0 := (roughBand_pos hmR).ne'
    have hmrough := (mem_filter.mp hmR).2
    have hpm : p ≤ m := hmin.trans (Nat.minFac_le (roughBand_pos hmR))
    have hprodrough : ∀ q ∈ (p*m).primeFactors, z < (q : ℝ) := by
      intro q hq
      rw [Nat.primeFactors_mul hp.ne_zero hm0, hp.primeFactors] at hq
      rcases mem_union.mp hq with hqp | hqm
      · simpa only [mem_singleton.mp hqp] using hpz
      · exact hmrough q hqm
    have hprod : p*m ∈ roughBand U V z := mem_filter.mpr
      ⟨mem_Ioc.mpr ⟨(Nat.floor_lt (by linarith : 0 ≤ U)).mpr hprodlo,
        Nat.le_floor hprodhi⟩, hprodrough⟩
    apply mem_filter.mpr
    refine ⟨mem_Icc.mpr ⟨hpm, (mem_Ioc.mp (mem_filter.mp hmR).1).2⟩, hprod, ?_⟩
    intro q hq
    exact hmin.trans (Nat.minFac_le_of_dvd (Nat.prime_of_mem_primeFactors hq).two_le
      (Nat.dvd_of_mem_primeFactors hq))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_part_of_rough_band {U V z : ℝ} (hU : 0 ≤ U) (hV : 0 ≤ V) :
    (roughBand U V z).filter Nat.Prime = primeBand (max U z) V := by
  classical
  ext p
  simp only [mem_filter, roughBand, mem_Ioc, Nat.floor_lt hU, Nat.le_floor_iff hV,
    mem_primeBand_iff (hU.trans (le_max_left _ _)) hV, max_lt_iff]
  constructor
  · rintro ⟨⟨⟨hUp, hpV⟩, hrough⟩, hp⟩
    have hpz : z < (p : ℝ) := hrough p (by rw [hp.primeFactors]; exact mem_singleton_self _)
    exact ⟨hp, ⟨hUp, hpz⟩, hpV⟩
  · rintro ⟨hp, ⟨hUp, hpz⟩, hpV⟩
    refine ⟨⟨⟨hUp, hpV⟩, ?_⟩, hp⟩
    intro q hq
    rw [hp.primeFactors] at hq
    simpa only [mem_singleton.mp hq] using hpz
end Bounty
end
section
open Finset Classical
namespace Bounty
section Indexed
variable {K X : Type*} (E : K → X → Type*) [∀ k x, Fintype (E k x)]
    (target : ∀ k x, E k x → X) (weight : ∀ k x, E k x → ℝ)
end Indexed
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_bounded_skeleton_length_cost {P : Type*}
    (n : P → ℕ) (Δ D : ℤ) (ρ V v : ℝ)
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1) (hV : 0 ≤ V) (hv : 0 < v)
    (t B : ℕ) (s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B)
    (sk : UnrestrictedLocalEdgeSkeleton n Δ D t B s) :
    |unrestrictedBoundedSkeletonMass n Δ D ρ V t B s sk.1 sk.2.1 sk.2.2| *
      v ^ unrestrictedSkeletonOutputCount n Δ D t B s sk ≤
    (ρ ^ ((unrestrictedResidueEligible n Δ D s.2.2).card - sk.2.1.card) / V ^ sk.2.1.card) *
      (v ^ s.2.1.val * (v ^ sk.1.card / v ^ sk.2.1.card)) := by
  have hout : v ^ (unrestrictedEdgeOutput s.1 s.2.2 (unrestrictedResidueSeed n)
      (unrestrictedResidueTransport n Δ) sk.1 sk.2.1 sk.2.2).1 =
      v ^ s.2.1.val * (v ^ sk.1.card / v ^ sk.2.1.card) := by
    simpa only [unrestrictedEdgeOutput, Fintype.card_coe] using
      unrestrictedEdgeMemory_weight s.2.2 (unrestrictedResidueTransport n Δ)
        (unrestrictedStoredTuple s.1 (unrestrictedResidueSeed n) sk.1) sk.2.2 hv.ne'
  have hdamp : ρ ^ orderedPredicateCount ⟨s.2.1.val, s.2.2⟩ unrestrictedResidueHit *
      ρ ^ orderedPredicateCount (unrestrictedEdgeOutput s.1 s.2.2 (unrestrictedResidueSeed n)
        (unrestrictedResidueTransport n Δ) sk.1 sk.2.1 sk.2.2) unrestrictedResidueHit ≤
      ρ ^ ((unrestrictedResidueEligible n Δ D s.2.2).card - sk.2.1.card) := by
    simpa only [unrestrictedEdgeOutput, Fintype.card_coe] using
      unrestrictedEdgeMemory_two_damping_le s.2.2 (unrestrictedResidueTransport n Δ)
        (unrestrictedStoredTuple s.1 (unrestrictedResidueSeed n) sk.1) unrestrictedResidueHit sk.2.2
        (unrestrictedResidueEligible_translated_hit n Δ D s.2.2) hρ0 hρ1
  rw [abs_of_nonneg (unrestricted_bounded_skeleton_mass_nonneg n Δ D ρ V hρ0 hV t B s sk.1 sk.2.1 sk.2.2)]
  by_cases hc : unrestrictedResidueStorageAllowed n D s.1 sk.1 ∧
      (unrestrictedEdgeOutput s.1 s.2.2 (unrestrictedResidueSeed n)
        (unrestrictedResidueTransport n Δ) sk.1 sk.2.1 sk.2.2).1 ≤ B
  · simp only [unrestrictedBoundedSkeletonMass, hc, if_true, unrestrictedSkeletonOutputCount]
    rw [hout]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_right hdamp (pow_nonneg hV _))
      (mul_nonneg (pow_nonneg hv.le _) (div_nonneg (pow_nonneg hv.le _) (pow_nonneg hv.le _)))
  · simp only [unrestrictedBoundedSkeletonMass, hc, if_false, zero_mul]
    exact mul_nonneg (div_nonneg (pow_nonneg hρ0 _) (pow_nonneg hV _))
      (mul_nonneg (pow_nonneg hv.le _) (div_nonneg (pow_nonneg hv.le _) (pow_nonneg hv.le _)))
end Bounty
end
section
open Finset Filter
open scoped Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem logarithmic_shifted_prime_avoidance_product_tendsto :
    Tendsto (fun z : ℝ => Real.log z * shiftedPrimeAvoidanceProduct z) atTop
      (𝓝 (shiftedSieveRatioConstant * Mertens.primeProductLimitConstant)) := by
  have ht := odd_prime_correction_product_tendsto.mul logarithmic_prime_avoidance_product_tendsto
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (2 : ℝ)] with z hz
  rw [shifted_prime_avoidance_product_factorization hz]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exponential_shifted_prime_avoidance_product_tendsto {b : ℝ} (hb : 0 < b) :
    Tendsto (fun L : ℝ => L * shiftedPrimeAvoidanceProduct (Real.exp (b*L))) atTop
      (𝓝 (shiftedSieveRatioConstant * Mertens.primeProductLimitConstant/b)) := by
  have he : Tendsto (fun L : ℝ => Real.exp (b*L)) atTop atTop :=
    Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hb)
  have h := (logarithmic_shifted_prime_avoidance_product_tendsto.comp he).div_const b
  convert h using 1
  ext L
  simp only [Function.comp_apply, Real.log_exp]
  field_simp
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
end Bounty
end
section
open Finset Classical
namespace Bounty
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_transfer_mask_difference {G : Type*} [Fintype G]
    (p q : G → Prop) [DecidablePred p] [DecidablePred q] :
    (∏ g, if p g then (1 : ℝ) else 0) -
      (∏ g, if p g ∧ q g then (1 : ℝ) else 0) =
      if (∀ g, p g) ∧ (∃ g, ¬ q g) then 1 else 0 := by
  simp only [Fintype.prod_ite_zero, prod_const_one]
  have hh : (∀ g, p g ∧ q g) ↔ (∀ g, p g) ∧ (∀ g, q g) := forall_and
  simp only [hh]
  by_cases hp : ∀ g, p g
  · by_cases hq : ∀ g, q g
    · simp [hp, hq]
    · have hq' : ∃ g, ¬ q g := not_forall.mp hq
      simp [hp, hq, hq']
  · simp [hp]
section
variable {G : Type*} [Fintype G] [DecidableEq G]
  {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
  (Δ D : G → ℤ) (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
  (t : G → ℕ) (B : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def unrestrictedStorageOnlyProduct :=
  unrestrictedCoupledCutoffProductOperator n Δ D μ ρ V t B
    (fun _ e => if (∀ g, (e g).2.1 = ∅) ∧ (∃ g, (e g).1 ≠ ∅) then 1 else 0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def unrestrictedReversePromotionOnlyProduct :=
  unrestrictedCoupledCutoffProductOperator n (fun g => -Δ g) D μ ρ V t B
    (fun _ e => ((∏ g, V g ^ (e g).2.1.card / V g ^ (e g).1.card : ℝ) : ℂ) *
      (if (∀ g, (e g).1 = ∅) ∧ (∃ g, (e g).2.1 ≠ ∅) then 1 else 0))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_storage_only_product_difference
    (f : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t B → ℂ) :
    unrestrictedStorageOnlyProduct n Δ D μ ρ V t B f =
      fun s => productMemoryCutoff (unrestrictedRealSlotProduct n Δ D μ ρ V t B
          (fun _ _ T => if T = ∅ then 1 else 0) (productMemoryCutoff f)) s -
        productMemoryCutoff (unrestrictedRealSlotProduct n Δ D μ ρ V t B
          (fun _ S T => if T = ∅ ∧ S = ∅ then 1 else 0) (productMemoryCutoff f)) s := by
  rw [unrestricted_real_slot_product_eq_coupled, unrestricted_real_slot_product_eq_coupled]
  funext s
  unfold unrestrictedStorageOnlyProduct unrestrictedCoupledCutoffProductOperator productMemoryCutoff
  split_ifs with hcap
  · simp only [unrestrictedCoupledProductOperator, finiteProductEventAction]
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro e he
    have hm := finite_transfer_mask_difference (fun g => (e g).2.1 = ∅)
      (fun g => (e g).1 = ∅)
    have hc := congrArg (fun r : ℝ => (r : ℂ)) hm
    have hcast (p : Prop) [Decidable p] : Complex.ofReal (if p then (1 : ℝ) else 0) =
        if p then (1 : ℂ) else 0 := by split_ifs <;> rfl
    simp only [Complex.ofReal_sub, hcast] at hc
    rw [← sub_mul, ← mul_sub, hc]
  · simp only [sub_self]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_reverse_promotion_only_product_difference
    (f : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t B → ℂ) :
    unrestrictedReversePromotionOnlyProduct n Δ D μ ρ V t B f =
      fun s => productMemoryCutoff (unrestrictedRealSlotProduct n (fun g => -Δ g) D μ ρ V t B
          (fun g S T => V g ^ T.card / V g ^ S.card * (if S = ∅ then 1 else 0))
          (productMemoryCutoff f)) s -
        productMemoryCutoff (unrestrictedRealSlotProduct n (fun g => -Δ g) D μ ρ V t B
          (fun g S T => V g ^ T.card / V g ^ S.card * (if S = ∅ ∧ T = ∅ then 1 else 0))
          (productMemoryCutoff f)) s := by
  rw [unrestricted_real_slot_product_eq_coupled, unrestricted_real_slot_product_eq_coupled]
  funext s
  unfold unrestrictedReversePromotionOnlyProduct unrestrictedCoupledCutoffProductOperator productMemoryCutoff
  split_ifs with hcap
  · simp only [unrestrictedCoupledProductOperator, finiteProductEventAction]
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro e he
    have hm := finite_transfer_mask_difference (fun g => (e g).1 = ∅)
      (fun g => (e g).2.1 = ∅)
    have hc := congrArg (fun r : ℝ => (r : ℂ)) hm
    have hcast (p : Prop) [Decidable p] : Complex.ofReal (if p then (1 : ℝ) else 0) =
        if p then (1 : ℂ) else 0 := by split_ifs <;> rfl
    simp only [Complex.ofReal_sub, hcast] at hc
    simp only [prod_mul_distrib, Complex.ofReal_mul]
    rw [← sub_mul, ← mul_sub, ← mul_sub, hc]
  · simp only [sub_self]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_storage_only_product_symmetric
    (f : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t B → ℂ)
    (hf : ProductMemorySymmetric f) :
    ProductMemorySymmetric (unrestrictedStorageOnlyProduct n Δ D μ ρ V t B f) := by
  rw [unrestricted_storage_only_product_difference]
  have ha := productMemoryCutoff_symmetric _
    (unrestricted_real_slot_product_symmetric n Δ D μ ρ V t B
      (fun _ _ T => if T = ∅ then 1 else 0) (productMemoryCutoff f)
      (productMemoryCutoff_symmetric f hf))
  have hb := productMemoryCutoff_symmetric _
    (unrestricted_real_slot_product_symmetric n Δ D μ ρ V t B
      (fun _ S T => if T = ∅ ∧ S = ∅ then 1 else 0) (productMemoryCutoff f)
      (productMemoryCutoff_symmetric f hf))
  intro x j τ
  dsimp only
  rw [ha x j τ, hb x j τ]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_reverse_promotion_only_product_symmetric
    (f : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t B → ℂ)
    (hf : ProductMemorySymmetric f) :
    ProductMemorySymmetric (unrestrictedReversePromotionOnlyProduct n Δ D μ ρ V t B f) := by
  rw [unrestricted_reverse_promotion_only_product_difference]
  have ha := productMemoryCutoff_symmetric _
    (unrestricted_real_slot_product_symmetric n (fun j => -Δ j) D μ ρ V t B
      (fun j S T => V j ^ T.card / V j ^ S.card * (if S = ∅ then 1 else 0))
      (productMemoryCutoff f) (productMemoryCutoff_symmetric f hf))
  have hb := productMemoryCutoff_symmetric _
    (unrestricted_real_slot_product_symmetric n (fun j => -Δ j) D μ ρ V t B
      (fun j S T => V j ^ T.card / V j ^ S.card * (if S = ∅ ∧ T = ∅ then 1 else 0))
      (productMemoryCutoff f) (productMemoryCutoff_symmetric f hf))
  intro x j τ
  dsimp only
  rw [ha x j τ, hb x j τ]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_storage_only_product_pairing
    (hV : ∀ g, V g ≠ 0)
    (f g : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t B → ℂ)
    (hf : ProductMemorySymmetric f) (hg : ProductMemorySymmetric g) :
    (∑ s, (productMemoryWeight μ (fun j => unrestrictedResidueWeight (μ j)) s : ℂ) *
      f s * unrestrictedStorageOnlyProduct n Δ D μ ρ V t B g s) =
    ∑ s, (productMemoryWeight μ (fun j => unrestrictedResidueWeight (μ j)) s : ℂ) *
      unrestrictedReversePromotionOnlyProduct n Δ D μ ρ V t B f s * g s := by
  rw [unrestricted_storage_only_product_difference,
    unrestricted_reverse_promotion_only_product_difference]
  simp only [mul_sub, sub_mul, sum_sub_distrib]
  rw [unrestricted_real_slot_cutoff_pairing n Δ D μ ρ V t B hV
      (fun _ _ T => if T = ∅ then 1 else 0) f g hf hg,
    unrestricted_real_slot_cutoff_pairing n Δ D μ ρ V t B hV
      (fun _ S T => if T = ∅ ∧ S = ∅ then 1 else 0) f g hf hg]
end
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_aimeBeyond_bilinear_transpose {X R : Type*} [Fintype X] [Fintype R]
    (μ : X → ℝ) (A T : (X → ℂ) → X → ℂ) (τ : R ≃ R)
    (f g : X → R → ℂ)
    (hpair : ∀ r q, (∑ x, (μ x : ℂ) * f x r * A (fun y => g y q) x) =
      ∑ x, (μ x : ℂ) * T (fun y => f y r) x * g x q) :
    (∑ r, ∑ x, (μ x : ℂ) * f x r * A (fun y => g y (τ r)) x) =
      ∑ r, ∑ x, (μ x : ℂ) * T (fun y => f y (τ.symm r)) x * g x r := by
  calc
    _ = ∑ r, ∑ x, (μ x : ℂ) * T (fun y => f y r) x * g x (τ r) := by
      apply sum_congr rfl
      intro r hr
      exact hpair r (τ r)
    _ = _ := by
      simpa only [Equiv.symm_apply_apply] using τ.sum_comp
        (fun r => ∑ x, (μ x : ℂ) * T (fun y => f y (τ.symm r)) x * g x r)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_aimeBeyond_fiber_average_pairing {C X R : Type*}
    [Fintype X] [Fintype R] {A : C → Type*} [∀ c, Fintype (A c)]
    (μ : X → ℝ) (ω : ∀ c, A c → ℝ)
    (T U : ∀ c, A c → (X → ℂ) → X → ℂ) (τ : ∀ c, A c → R ≃ R)
    (f g : C → X → R → ℂ) (c : C)
    (hpair : ∀ a r q, (∑ x, (μ x : ℂ) * f c x r * T c a (fun y => g c y q) x) =
      ∑ x, (μ x : ℂ) * U c a (fun y => f c y r) x * g c x q) :
    (∑ r, ∑ x, (μ x : ℂ) * f c x r * finiteExternalFiberAverage ω T τ g c x r) =
      ∑ r, ∑ x, (μ x : ℂ) *
        finiteExternalFiberAverage ω U (fun c a => (τ c a).symm) f c x r * g c x r := by
  unfold finiteExternalFiberAverage
  simp only [mul_sum, sum_mul]
  have hrotate (H : R → X → A c → ℂ) :
      (∑ r, ∑ x, ∑ a, H r x a) = ∑ a, ∑ r, ∑ x, H r x a := by
    calc
      _ = ∑ r, ∑ a, ∑ x, H r x a := by
        apply sum_congr rfl
        intro r hr
        exact sum_comm
      _ = _ := sum_comm
  rw [hrotate, hrotate]
  apply sum_congr rfl
  intro a ha
  have h := congrArg (fun z : ℂ => (ω c a : ℂ) * z)
    (finite_aimeBeyond_bilinear_transpose μ (T c a) (U c a) (τ c a)
      (f c) (g c) (hpair a))
  simpa only [mul_sum, mul_assoc, mul_comm, mul_left_comm] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem equiv_aimeBeyond_fiber_average_pairing {X C Y R : Type*}
    [Fintype X] [Fintype C] [Fintype Y] [Fintype R]
    {A : C → Type*} [∀ c, Fintype (A c)]
    (e : X ≃ C × Y) (W : X → ℝ) (κ : C → ℝ) (μ : Y → ℝ)
    (hW : ∀ c y, W (e.symm (c, y)) = κ c * μ y)
    (ω : ∀ c, A c → ℝ) (T U : ∀ c, A c → (Y → ℂ) → Y → ℂ)
    (τ : ∀ c, A c → R ≃ R) (f g : X → R → ℂ)
    (hpair : ∀ c a r q,
      (∑ y, (μ y : ℂ) * f (e.symm (c, y)) r * T c a (fun z => g (e.symm (c, z)) q) y) =
      ∑ y, (μ y : ℂ) * U c a (fun z => f (e.symm (c, z)) r) y * g (e.symm (c, y)) q) :
    (∑ r, ∑ x, (W x : ℂ) * f x r * equivExternalFiberAverage e ω T τ g x r) =
      ∑ r, ∑ x, (W x : ℂ) *
        equivExternalFiberAverage e ω U (fun c a => (τ c a).symm) f x r * g x r := by
  have hs (u v : X → R → ℂ) :
      (∑ r, ∑ x, (W x : ℂ) * u x r * v x r) =
      ∑ c, (κ c : ℂ) * ∑ r, ∑ y, (μ y : ℂ) * u (e.symm (c, y)) r * v (e.symm (c, y)) r := by
    simp_rw [← e.symm.sum_comp]
    simp only [Fintype.sum_prod_type, hW, Complex.ofReal_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro c hc
    simp only [mul_sum, mul_assoc]
  rw [hs, hs]
  apply sum_congr rfl
  intro c hc
  congr 1
  have h := finite_aimeBeyond_fiber_average_pairing μ ω T U τ
    (fun c y r => f (e.symm (c, y)) r) (fun c y r => g (e.symm (c, y)) r) c (hpair c)
  simpa only [equivExternalFiberAverage, Equiv.apply_symm_apply] using h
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
theorem physical_group_residue_vertex_expectation {G : Type*} [Fintype G]
    [DecidableEq G] {P : G → Finset ℕ} {J ell : ℕ} (groups : Finset G)
    [∀ a : ↥(physicalPrimeGroups P groups), NeZero a.val.2.val]
    (hP : Pairwise (fun g h => Disjoint (P g) (P h)))
    (hprime : ∀ g p, p ∈ P g → p.Prime)
    (labels : ℕ → PhysicalMarkLists P J ell) (visits : Finset ℕ)
    (offset : ℕ → ℤ) (q : ℕ → ℝ) :
    (∑ r : PhysicalGroupResidues P groups,
      (∏ a : ↥(physicalPrimeGroups P groups), 1 / (a.val.2.val : ℝ)) *
      ∏ j ∈ visits, physicalResidueVertexWeight
        (fun g : ↥groups => labels j g.val) (q j)
        (physicalTranslateResidues (physicalGroupResidueVector r) (offset j))) =
    ∏ a : ↥(physicalPrimeGroups P groups),
      (∑ z : ZMod a.val.2.val, activeResidueWeight visits
        (visits.filter (fun j => a.val ∈ physicalMarkedPrimes (labels j)))
        (fun j => -(offset j : ZMod a.val.2.val)) (fun j => 1 - q j) z) /
      (a.val.2.val : ℝ) := by
  classical
  simp only [← physical_group_residue_path_factorization hP hprime]
  let f := fun (a : ↥(physicalPrimeGroups P groups)) (z : ZMod a.val.2.val) =>
    activeResidueWeight visits
      (visits.filter (fun j => a.val ∈ physicalMarkedPrimes (labels j)))
      (fun j => -(offset j : ZMod a.val.2.val)) (fun j => 1 - q j) z
  change (∑ r : PhysicalGroupResidues P groups,
    (∏ a : ↥(physicalPrimeGroups P groups), 1 / (a.val.2.val : ℝ)) * ∏ a, f a (r a)) =
    ∏ a, (∑ z, f a z) / (a.val.2.val : ℝ)
  have he : ∀ r : PhysicalGroupResidues P groups,
      (∏ a : ↥(physicalPrimeGroups P groups), 1 / (a.val.2.val : ℝ)) * ∏ a, f a (r a) =
      ∏ a, f a (r a) / (a.val.2.val : ℝ) := by
    intro r
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro a _
    ring
  simp only [he]
  simpa only [← sum_div] using
    (Fintype.prod_sum (fun (a : ↥(physicalPrimeGroups P groups))
      (z : ZMod a.val.2.val) => f a z / (a.val.2.val : ℝ))).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_residue_vertex_pool_expectation {G : Type*} [Fintype G]
    [DecidableEq G] {P : G → Finset ℕ} [∀ a : PhysicalPrime P, NeZero a.2.val]
    {J ell : ℕ} (groups : Finset G)
    (hP : Pairwise (fun g h => Disjoint (P g) (P h)))
    (hprime : ∀ g p, p ∈ P g → p.Prime)
    (labels : ℕ → PhysicalMarkLists P J ell) (visits : Finset ℕ)
    (offset : ℕ → ℤ) (q : ℕ → ℝ) :
    (∑ r : PhysicalGroupResidues P groups,
      (∏ a : ↥(physicalPrimeGroups P groups), 1 / (a.val.2.val : ℝ)) *
      ∏ j ∈ visits, physicalResidueVertexWeight
        (fun g : ↥groups => labels j g.val) (q j)
        (physicalTranslateResidues (physicalGroupResidueVector r) (offset j))) =
    poolPathResidueExpectation (fun a : PhysicalPrime P => a.2.val)
      (physicalPrimeGroups P groups) visits
      (fun a => visits.filter (fun j => a ∈ physicalMarkedPrimes (labels j)))
      (fun a j => -(offset j : ZMod a.2.val)) (fun j => 1 - q j) := by
  rw [physical_group_residue_vertex_expectation groups hP hprime]
  exact prod_coe_sort (physicalPrimeGroups P groups) (fun a =>
    (∑ z : ZMod a.2.val, activeResidueWeight visits
      (visits.filter (fun j => a ∈ physicalMarkedPrimes (labels j)))
      (fun j => -(offset j : ZMod a.2.val)) (fun j => 1 - q j) z) / (a.2.val : ℝ))
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_residue_run_normalization {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} [∀ a : PhysicalPrime P, NeZero a.2.val] {J ell : ℕ}
    (groups : Finset G) (V : G → ℝ) (L : ℕ → PhysicalMarkLists P J ell)
    (C : ℕ → G → Finset (Fin J)) (n : ℕ)
    (h : (a : PhysicalPrime P) → ℕ → ZMod a.2.val) (η : ℕ → ℝ) (b : PhysicalPrime P → ℝ)
    (hnew : ∀ j < n, ∀ g ∈ groups,
      (physicalGroupMarks (L (j + 1)) g \ physicalGroupMarks (L j) g).card = ell + (C j g).card)
    (hb : ∀ a : PhysicalPrime P, a.1 ∈ groups →
      b a = 1 - (∑ j ∈ range (n + 1), η j) / a.2.val)
    (hb0 : ∀ a : PhysicalPrime P, a.1 ∈ groups → b a ≠ 0) :
    physicalGroupPathMass V groups C ell n *
      poolPathResidueExpectation (fun a : PhysicalPrime P => a.2.val)
        (physicalPrimeGroups P groups) (range (n + 1))
        (fun a => (range (n + 1)).filter (fun j => a ∈ physicalMarkedPrimes (L j))) h η =
      (∏ a ∈ physicalPrimeGroups P groups, b a) *
        ∏ a ∈ physicalPrimeGroups P groups,
          ghostPhaseRunHistory (fun j => decide (a ∈ physicalMarkedPrimes (L j)))
            (h a) η ((a.2.val : ℝ) * b a)⁻¹ (V a.1) n := by
  classical
  rw [show physicalGroupPathMass V groups C ell n =
    ∏ a ∈ physicalPrimeGroups P groups,
      (V a.1)⁻¹ ^ ghostPhaseRunCount (fun j => decide (a ∈ physicalMarkedPrimes (L j))) n from
        (physical_selected_group_run_weights groups V L C n hnew).symm]
  unfold poolPathResidueExpectation
  rw [← prod_mul_distrib, ← prod_mul_distrib]
  apply prod_congr rfl
  intro a ha
  have hag : a.1 ∈ groups := by simpa [physicalPrimeGroups] using ha
  symm
  simpa only [ZMod.card, decide_eq_true_eq] using
    ghost_phase_run_history_residue_identity
      (fun j => decide (a ∈ physicalMarkedPrimes (L j))) (h a) η (V a.1) n (b a)
      (by simpa only [ZMod.card] using hb a hag) (hb0 a hag)
end Bounty
end
section
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_phase_zero_frequency (D : ℕ) : physicalPhase 0 D = 1 := by
  simp only [physicalPhase, zero_mul, Complex.ofReal_zero, Complex.exp_zero]
section Groups
variable {G : Type*} [Fintype G] {P : G → Finset ℕ} {J ell : ℕ}
  (small : G → Prop) (C : G → Finset (Fin J)) (ζ : ℝ)
  (K : PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P C → ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalCoupledBigCoefficient
    (Ls Rs : PhysicalMarkLists (fun g : {g // small g} => P g.val) J ell)
    (as : PhysicalAuxLabels (fun g : {g // small g} => P g.val) (fun g => C g.val))
    (Lb Rb : PhysicalMarkLists (fun g : {g // ¬small g} => P g.val) J ell)
    (ab : PhysicalAuxLabels (fun g : {g // ¬small g} => P g.val) (fun g => C g.val)) : ℂ :=
  K ((physicalMarkGroupSplit small P J ell).symm (Ls, Lb))
      ((physicalMarkGroupSplit small P J ell).symm (Rs, Rb))
      ((physicalAuxGroupSplit small P J C).symm (as, ab)) *
    physicalPhase ζ (physicalD (fun g : {g // small g} => C g.val) Ls as *
      physicalD (fun g : {g // ¬small g} => C g.val) Lb ab)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_coupled_big_coefficient_restrict
    (a : PhysicalAuxLabels P C) (L R : PhysicalMarkLists P J ell) :
    physicalCoupledBigCoefficient small C ζ K
      (fun g => L g.val) (fun g => R g.val) (fun g => a g.val)
      (fun g => L g.val) (fun g => R g.val) (fun g => a g.val) =
      K L R a * physicalPhase ζ
        (physicalD (fun g : {g // small g} => C g.val) (fun g => L g.val) (fun g => a g.val) *
          physicalD (fun g : {g // ¬small g} => C g.val) (fun g => L g.val) (fun g => a g.val)) := by
  simp only [physicalCoupledBigCoefficient, physical_mark_group_merge_restrict,
    physical_aux_group_merge_restrict]
end Groups
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_path_mass_restriction {G : Type*} [DecidableEq G] {J : ℕ}
    (V : G → ℝ) (groups : Finset G) (C : ℕ → G → Finset (Fin J)) (ell n : ℕ) :
    physicalGroupPathMass V groups C ell n =
      physicalStateMass (fun g : ↥groups => V g.val) J ell *
      ∏ j ∈ range n, physicalCompletionMass (fun g : ↥groups => V g.val)
        (fun g : ↥groups => C j g.val) ell := by
  rw [physical_group_path_mass_factors]
  unfold physicalStateMass physicalCompletionMass
  congr 1
  · exact (prod_coe_sort groups (fun g => 1 / (V g) ^ (J + ell))).symm
  · apply prod_congr rfl
    intro j hj
    exact (prod_coe_sort groups (fun g => 1 / (V g) ^ (ell + (C j g).card))).symm
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Reindex
variable {G H : Type*} (e : G ≃ H) {P : G → Finset ℕ} {J ell : ℕ}
  (C : G → Finset (Fin J))
  (K : PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P C → ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalGroupReindexedCoefficient
    (L R : PhysicalMarkLists (fun h => P (e.symm h)) J ell)
    (a : PhysicalAuxLabels (fun h => P (e.symm h)) (fun h => C (e.symm h))) : ℂ :=
  K ((physicalMarkGroupReindex e P J ell).symm L) ((physicalMarkGroupReindex e P J ell).symm R)
    ((physicalAuxGroupReindex e P J C).symm a)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_reindexed_coefficient_apply (a : PhysicalAuxLabels P C)
    (L R : PhysicalMarkLists P J ell) :
    physicalGroupReindexedCoefficient e C K (physicalMarkGroupReindex e P J ell L)
      (physicalMarkGroupReindex e P J ell R) (physicalAuxGroupReindex e P J C a) = K L R a := by
  simp only [physicalGroupReindexedCoefficient, Equiv.symm_apply_apply]
variable [Fintype G] [Fintype H]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_bare_pattern_group_reindex (V : G → ℝ) (ζ : ℝ)
    (a : PhysicalAuxLabels P C) (L R : PhysicalMarkLists P J ell) :
    physicalBarePatternScalar (fun h => V (e.symm h)) (fun h => C (e.symm h)) ζ
      (physicalGroupReindexedCoefficient e C K) (physicalAuxGroupReindex e P J C a)
      (physicalMarkGroupReindex e P J ell L) (physicalMarkGroupReindex e P J ell R) =
      physicalBarePatternScalar V C ζ K a L R := by
  simp only [physicalBarePatternScalar, physical_list_admissible_group_reindex,
    physical_aux_mass_group_reindex, physical_completion_mass_group_reindex,
    physical_D_group_reindex, physical_group_reindexed_coefficient_apply]
end Reindex
end Bounty
end
section
open Complex Topology Filter Interval Set Asymptotics
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma div_cpow_eq_cpow_neg (a x s : ℂ) : a / x ^ s = a * x ^ (-s) := by
  rw [div_eq_mul_inv, cpow_neg]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma div_rpow_eq_rpow_neg (a x s : ℝ) (hx : 0 ≤ x) : a / x ^ s = a * x ^ (-s) := by
  rw [div_eq_mul_inv, Real.rpow_neg hx]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem analyticAt_riemannZeta {s : ℂ} (s_ne_one : s ≠ 1) :
  AnalyticAt ℂ riemannZeta s := by
  apply Complex.analyticAt_iff_eventually_differentiableAt.mpr
  filter_upwards [eventually_ne_nhds s_ne_one] with z hz using differentiableAt_riemannZeta hz
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def riemannZeta0 (N : ℕ) (s : ℂ) : ℂ :=
  (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) +
  (- N ^ (1 - s)) / (1 - s) + (- N ^ (-s)) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma riemannZeta0_apply (N : ℕ) (s : ℂ) : riemannZeta0 N s =
    (∑ n ∈ Finset.range (N + 1), 1 / (n : ℂ) ^ s) +
    ((- N ^ (1 - s)) / (1 - s) + (- N ^ (-s)) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))) := by
  simp_rw [riemannZeta0, div_cpow_eq_cpow_neg]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Real.differentiableAt_cpow_const_of_ne (s : ℂ) {x : ℝ} (xpos : 0 < x) :
    DifferentiableAt ℝ (fun (x : ℝ) ↦ (x : ℂ) ^ s) x := by
  apply DifferentiableAt.comp_ofReal (e := fun z ↦ z ^ s)
  apply DifferentiableAt.cpow (by simp) (by simp) (by simp [xpos])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Complex.one_div_cpow_eq {s : ℂ} {x : ℝ} (x_ne : x ≠ 0) :
    1 / (x : ℂ) ^ s = (x : ℂ) ^ (-s) := by
  refine (eq_one_div_of_mul_eq_one_left ?_).symm
  rw [← cpow_add _ _ <| mod_cast x_ne, neg_add_cancel, cpow_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma sum_eq_int_deriv {φ : ℝ → ℂ} {a b : ℝ} (apos : 0 ≤ a) (a_lt_b : a < b)
    (φDiff : ∀ x ∈ [[a, b]], HasDerivAt φ (deriv φ x) x)
    (derivφCont : ContinuousOn (deriv φ) [[a, b]]) :
    ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊b⌋₊, φ n =
      (∫ x in a..b, φ x) + (⌊b⌋₊ + 1 / 2 - b) * φ b - (⌊a⌋₊ + 1 / 2 - a) * φ a
        - ∫ x in a..b, (⌊x⌋ + 1 / 2 - x) * deriv φ x := by
  rw [uIcc_of_le a_lt_b.le] at φDiff
  convert sum_eq_integral_add_integral_deriv apos a_lt_b.le (fun t ht ↦ (φDiff t ht).differentiableAt) derivφCont using 1
  unfold B1
  push_cast
  suffices ∫ (x : ℝ) in a..b, (↑⌊x⌋ + 1 / 2 - ↑x) * deriv φ x = -∫ (t : ℝ) in a..b, deriv φ t * (↑t - ↑⌊t⌋₊ - 1 / 2) by
    rw [this]
    ring_nf!
  rw [← intervalIntegral.integral_neg]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [uIcc_of_le a_lt_b.le, mem_Icc] at hx
  rw [← Int.natCast_floor_eq_floor (by linarith)]
  norm_cast
  push_cast
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma xpos_of_uIcc {a b : ℕ} (ha : a ∈ Ioo 0 b) {x : ℝ} (x_in : x ∈ [[(a : ℝ), b]]) :
    0 < x := by
  rw [uIcc_of_le (by exact_mod_cast ha.2.le), mem_Icc] at x_in
  linarith [(by exact_mod_cast ha.1 : (0 : ℝ) < a)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ZetaSum_aux1₁ {a b : ℕ} {s : ℂ} (s_ne_one : s ≠ 1) (ha : a ∈ Ioo 0 b) :
    (∫ (x : ℝ) in a..b, 1 / (x : ℂ) ^ s) =
    (b ^ (1 - s) - a ^ (1 - s)) / (1 - s) := by
  convert integral_cpow (a := a) (b := b) (r := -s) ?_ using 1
  · refine intervalIntegral.integral_congr fun x hx ↦ one_div_cpow_eq ?_
    exact (xpos_of_uIcc ha hx).ne'
  · norm_cast; ring_nf
  · right; refine ⟨(by grind), ?_⟩
    exact fun hx ↦ (lt_self_iff_false 0).mp <| xpos_of_uIcc ha hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ZetaSum_aux1φDiff {s : ℂ} {x : ℝ} (xpos : 0 < x) :
    HasDerivAt (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) (deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) x) x := by
  exact hasDerivAt_deriv_iff.mpr <|
    DifferentiableAt.div (differentiableAt_const _)
      (Real.differentiableAt_cpow_const_of_ne s xpos) (by simp [cpow_eq_zero_iff, xpos.ne'])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ZetaSum_aux1φderiv {s : ℂ} (s_ne_zero : s ≠ 0) {x : ℝ} (xpos : 0 < x) :
    deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s) x = (fun (x : ℝ) ↦ -s * (x : ℂ) ^ (-(s + 1))) x := by
  let r := -s - 1
  have r_add1_ne_zero : r + 1 ≠ 0 := fun hr ↦ by simp [neg_ne_zero.mpr s_ne_zero, r] at hr
  have r_ne_neg1 : r ≠ -1 := fun hr ↦ (hr ▸ r_add1_ne_zero) <| by norm_num
  have hasDeriv := hasDerivAt_ofReal_cpow_const' xpos.ne' r_ne_neg1
  have := hasDeriv.deriv ▸ deriv_const_mul (-s) (hasDeriv).differentiableAt
  convert! this using 2
  · ext y
    by_cases y_zero : (y : ℂ) = 0
    · simp only [y_zero, ne_eq, s_ne_zero, not_false_eq_true, zero_cpow, div_zero,
      r_add1_ne_zero, zero_div, mul_zero]
    · have : (y : ℂ) ^ s ≠ 0 := fun hy ↦ y_zero ((cpow_eq_zero_iff _ _).mp hy).1
      simp only [one_div, sub_add_cancel, cpow_neg, neg_mul, r]
      field_simp
  · simp only [r]
    ring_nf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ZetaSum_aux1derivφCont {s : ℂ} (s_ne_zero : s ≠ 0) {a b : ℕ} (ha : a ∈ Ioo 0 b) :
    ContinuousOn (deriv (fun (t : ℝ) ↦ 1 / (t : ℂ) ^ s)) [[a, b]] := by
  have : EqOn _ (fun (t : ℝ) ↦ -s * (t : ℂ) ^ (-(s + 1))) [[a, b]] :=
    fun x hx ↦ ZetaSum_aux1φderiv s_ne_zero <| xpos_of_uIcc ha hx
  refine continuous_ofReal.continuousOn.cpow_const ?_ |>.const_smul (c := -s) |>.congr this
  exact fun x hx ↦ ofReal_mem_slitPlane.mpr <| xpos_of_uIcc ha hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ZetaSum_aux1 {a b : ℕ} {s : ℂ} (s_ne_one : s ≠ 1) (s_ne_zero : s ≠ 0) (ha : a ∈ Ioo 0 b) :
    ∑ n ∈ Finset.Ioc a b, 1 / (n : ℂ) ^ s =
    (b ^ (1 - s) - a ^ (1 - s)) / (1 - s) + 1 / 2 * (1 / b ^ (s)) - 1 / 2 * (1 / a ^ s)
      + s * ∫ x in a..b, (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) := by
  let φ := fun (x : ℝ) ↦ 1 / (x : ℂ) ^ s
  let φ' := fun (x : ℝ) ↦ -s * (x : ℂ) ^ (-(s + 1))
  have xpos : ∀ x ∈ [[(a : ℝ), b]], 0 < x := fun x hx ↦ xpos_of_uIcc ha hx
  have φDiff : ∀ x ∈ [[(a : ℝ), b]], HasDerivAt φ (deriv φ x) x :=
    fun x hx ↦ ZetaSum_aux1φDiff (xpos x hx)
  have φderiv : ∀ x ∈ [[(a : ℝ), b]], deriv φ x = φ' x := by
    exact fun x hx ↦ ZetaSum_aux1φderiv s_ne_zero (xpos x hx)
  have derivφCont : ContinuousOn (deriv φ) [[a, b]] := ZetaSum_aux1derivφCont s_ne_zero ha
  convert sum_eq_int_deriv (by linarith) (by exact_mod_cast ha.2) φDiff derivφCont using 1
  · congr <;> simp only [Nat.floor_natCast]
  · rw [Nat.floor_natCast, Nat.floor_natCast, ← intervalIntegral.integral_const_mul]
    simp_rw [mul_div, ← mul_div, φ, ZetaSum_aux1₁ s_ne_one ha]
    conv => rhs; rw [sub_eq_add_neg]
    congr; any_goals norm_cast; simp only [one_div, add_sub_cancel_left]
    rw [← intervalIntegral.integral_neg, intervalIntegral.integral_congr]
    simp only [φ, one_div] at φderiv
    intro x hx; simp_rw [φderiv x hx, φ']; ring_nf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ZetaSum_aux1_1' {a b x : ℝ} (apos : 0 < a) (hx : x ∈ Icc a b) : 0 < x :=
  lt_of_lt_of_le apos hx.1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ZetaSum_aux1_1 {a b x : ℝ} (apos : 0 < a) (a_lt_b : a < b) (hx : x ∈ [[a, b]]) : 0 < x :=
  lt_of_lt_of_le apos (uIcc_of_le a_lt_b.le ▸ hx).1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ZetaSum_aux1_2 {a b : ℝ} {c : ℝ} (apos : 0 < a) (a_lt_b : a < b)
    (h : c ≠ 0 ∧ 0 ∉ [[a, b]]) :
    ∫ (x : ℝ) in a..b, 1 / x ^ (c+1) = (a ^ (-c) - b ^ (-c)) / c := by
  rw [(by ring : (a ^ (-c) - b ^ (-c)) / c = (b ^ (-c) - a ^ (-c)) / (-c))]
  have := integral_rpow (a := a) (b := b) (r := -c-1) (Or.inr ⟨by simp [h.1], h.2⟩)
  simp only [sub_add_cancel] at this
  rw [← this]
  apply intervalIntegral.integral_congr
  intro x hx
  have : 0 ≤ x := (ZetaSum_aux1_1 apos a_lt_b hx).le
  simp [div_rpow_eq_rpow_neg _ _ _ this, sub_eq_add_neg, add_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ZetaSum_aux1_3 (x : ℝ) : ‖(⌊x⌋ + 1/2 - x)‖ ≤ 1/2 :=
  abs_le.mpr ⟨(by linarith [Int.lt_floor_add_one x]), (by linarith [Int.floor_le x])⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ZetaSum_aux1_4' (x : ℝ) (hx : 0 < x) (s : ℂ) :
      ‖(⌊x⌋ + 1 / 2 - (x : ℝ)) / (x : ℂ) ^ (s + 1)‖ =
      ‖⌊x⌋ + 1 / 2 - x‖ / x ^ ((s + 1).re) := by
  simp_rw [norm_div, Complex.norm_cpow_eq_rpow_re_of_pos hx, ← norm_real]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ZetaSum_aux1_4 {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} :
  ∫ (x : ℝ) in a..b, ‖(↑⌊x⌋ + (1 : ℝ) / 2 - ↑x) / (x : ℂ) ^ (s + 1)‖ =
    ∫ (x : ℝ) in a..b, |⌊x⌋ + 1 / 2 - x| / x ^ (s + 1).re := by
  apply intervalIntegral.integral_congr
  exact fun x hx ↦ ZetaSum_aux1_4' x (ZetaSum_aux1_1 apos a_lt_b hx) s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ZetaSum_aux1_5a {a b : ℝ} (apos : 0 < a) {s : ℂ} (x : ℝ)
  (h : x ∈ Icc a b) : |↑⌊x⌋ + 1 / 2 - x| / x ^ (s.re + 1) ≤ 1 / x ^ (s.re + 1) := by
  apply div_le_div_of_nonneg_right _ _
  · exact le_trans (ZetaSum_aux1_3 x) (by norm_num)
  · apply Real.rpow_nonneg <| le_of_lt (ZetaSum_aux1_1' apos h)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ZetaSum_aux1_5b {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
  IntervalIntegrable (fun u ↦ 1 / u ^ (s.re + 1)) MeasureTheory.volume a b := by
  have hp : ContinuousOn (fun u : ℝ => u ^ (s.re + 1)) (Icc a b) :=
    continuousOn_id.rpow_const (fun x hx => Or.inl (ne_of_gt (ZetaSum_aux1_1' apos hx)))
  have hc : ContinuousOn (fun u : ℝ => (1 : ℝ) / u ^ (s.re + 1)) (Icc a b) :=
    (continuousOn_const : ContinuousOn (fun _ : ℝ => (1 : ℝ)) (Icc a b)).div hp
      (fun x hx => ne_of_gt (Real.rpow_pos_of_pos (ZetaSum_aux1_1' apos hx) _))
  exact hc.intervalIntegrable_of_Icc a_lt_b.le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
open MeasureTheory in
lemma measurable_floor_add_half_sub : Measurable fun (u : ℝ) ↦ ↑⌊u⌋ + 1 / 2 - u := by
  have hf : Measurable (fun u : ℝ => (⌊u⌋ : ℝ)) :=
    Measurable.comp (by exact fun _ _ => trivial) Int.measurable_floor
  exact (hf.add (measurable_const : Measurable (fun _ : ℝ => (1 / 2 : ℝ)))).sub measurable_id
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
open MeasureTheory in
lemma ZetaSum_aux1_5c {a b : ℝ} {s : ℂ} :
    let g : ℝ → ℝ := fun u ↦ |↑⌊u⌋ + 1 / 2 - u| / u ^ (s.re + 1);
    AEStronglyMeasurable g
      (Measure.restrict volume (Ι a b)) := by
  intro
  have hn : Measurable (fun u : ℝ => |(⌊u⌋ : ℝ) + 1 / 2 - u|) :=
    Erdos1057Adapter.rootContinuousAbs.measurable.comp measurable_floor_add_half_sub
  have hp : Measurable (fun u : ℝ => u ^ (s.re + 1)) := measurable_id.pow_const _
  exact (hn.div hp).aestronglyMeasurable
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ZetaSum_aux1_5d {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
  IntervalIntegrable (fun u ↦ |↑⌊u⌋ + 1 / 2 - u| / u ^ (s.re + 1)) MeasureTheory.volume a b := by
  set g : ℝ → ℝ := (fun u ↦ |↑⌊u⌋ + 1 / 2 - u| / u ^ (s.re + 1))
  apply ZetaSum_aux1_5b apos a_lt_b σpos |>.mono_fun ZetaSum_aux1_5c ?_
  filter_upwards with x
  simp only [Real.norm_eq_abs, one_div, norm_inv, abs_div, Erdos1057Adapter.rootAbsAbs]
  conv => rw [div_eq_mul_inv, ← one_div]; rhs; rw [← one_mul |x ^ (s.re + 1)|⁻¹]
  refine mul_le_mul ?_ (le_refl _) (by simp) <| by norm_num
  exact le_trans (ZetaSum_aux1_3 x) <| by norm_num
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ZetaSum_aux1_5 {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
  ∫ (x : ℝ) in a..b, |⌊x⌋ + 1 / 2 - x| / x ^ (s.re + 1) ≤
    ∫ (x : ℝ) in a..b, 1 / x ^ (s.re + 1) := by
  apply intervalIntegral.integral_mono_on (le_of_lt a_lt_b) ?_ ?_
  · exact ZetaSum_aux1_5a apos
  · exact ZetaSum_aux1_5d apos a_lt_b σpos
  · exact ZetaSum_aux1_5b apos a_lt_b σpos
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ZetaBnd_aux1a {a b : ℝ} (apos : 0 < a) (a_lt_b : a < b) {s : ℂ} (σpos : 0 < s.re) :
    ∫ x in a..b, ‖(⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (s + 1)‖ ≤
      (a ^ (-s.re) - b ^ (-s.re)) / s.re := by
  calc
    _ = ∫ x in a..b, |(⌊x⌋ + 1 / 2 - x)| / x ^ (s+1).re := ZetaSum_aux1_4 apos a_lt_b
    _ ≤ ∫ x in a..b, 1 / x ^ (s.re + 1) := ZetaSum_aux1_5 apos a_lt_b σpos
    _ = (a ^ (-s.re) - b ^ (-s.re)) / s.re := ?_
  refine ZetaSum_aux1_2 (c := s.re) apos a_lt_b ⟨ne_of_gt σpos, ?_⟩
  exact fun h ↦ (lt_self_iff_false 0).mp <| ZetaSum_aux1_1 apos a_lt_b h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Finset.Ioc_eq_Ico (M N : ℕ) : Finset.Ioc N M = Finset.Ico (N + 1) (M + 1) := by
  ext a; simp only [Finset.mem_Ioc, Finset.mem_Ico]; constructor <;> intro ⟨h₁, h₂⟩ <;> omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma finsetSum_tendsto_tsum {N : ℕ} {f : ℕ → ℂ} (hf : Summable f) :
    Tendsto (fun (k : ℕ) ↦ ∑ n ∈ Finset.Ico N k, f n) atTop (𝓝 (∑' (n : ℕ), f (n + N))) := by
  have := Summable.hasSum_iff_tendsto_nat hf (m := ∑' (n : ℕ), f n) |>.mp hf.hasSum
  have const := tendsto_const_nhds (α := ℕ) (x := ∑ i ∈ Finset.range N, f i) (f := atTop)
  have := Filter.Tendsto.sub this const
  rw [← hf.sum_add_tsum_nat_add N, add_comm, add_sub_cancel_right] at this
  apply this.congr'
  filter_upwards [Filter.mem_atTop (N + 1)]
  intro M hM
  rw [Finset.sum_Ico_eq_sub]
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Complex.cpow_tendsto {s : ℂ} (s_re_gt : 1 < s.re) :
    Tendsto (fun (x : ℕ) ↦ (x : ℂ) ^ (1 - s)) atTop (𝓝 0) := by
  have one_sub_s_re_ne : (1 - s).re ≠ 0 := by simp only [sub_re, one_re]; linarith
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [Complex.norm_natCast_cpow_of_re_ne_zero _ (one_sub_s_re_ne)]
  rw [(by simp only [sub_re, one_re, neg_sub] : (1 - s).re = - (s - 1).re)]
  apply (tendsto_rpow_neg_atTop _).comp tendsto_natCast_atTop_atTop; simp [s_re_gt]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Complex.cpow_inv_tendsto {s : ℂ} (hs : 0 < s.re) :
    Tendsto (fun (x : ℕ) ↦ ((x : ℂ) ^ s)⁻¹) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  simp_rw [norm_inv, Complex.norm_natCast_cpow_of_re_ne_zero _ <| ne_of_gt hs]
  apply Filter.Tendsto.inv_tendsto_atTop
  exact (tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ZetaSum_aux2a : ∃ C, ∀ (x : ℝ), ‖⌊x⌋ + 1 / 2 - x‖ ≤ C := by
  use 1 / 2; exact ZetaSum_aux1_3
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ZetaSum_aux3 {N : ℕ} {s : ℂ} (s_re_gt : 1 < s.re) :
    Tendsto (fun k ↦ ∑ n ∈ Finset.Ioc N k, 1 / (n : ℂ) ^ s) atTop
    (𝓝 (∑' (n : ℕ), 1 / (n + N + 1 : ℂ) ^ s)) := by
  let f := fun (n : ℕ) ↦ 1 / (n : ℂ) ^ s
  have hf := summable_one_div_nat_cpow.mpr s_re_gt
  simp_rw [Finset.Ioc_eq_Ico]
  convert finsetSum_tendsto_tsum (f := fun n ↦ f (n + 1)) (N := N) ?_ using 1
  · ext k
    rw [Finset.sum_Ico_add']
  · congr; ext n; simp only [one_div, Nat.cast_add, Nat.cast_one, f]
  · rwa [summable_nat_add_iff (k := 1)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma integrableOn_of_Zeta0_fun {N : ℕ} (N_pos : 0 < N) {s : ℂ} (s_re_gt : 0 < s.re) :
    MeasureTheory.IntegrableOn (fun (x : ℝ) ↦ (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1))) (Ioi N)
    MeasureTheory.volume := by
  obtain ⟨c, hc⟩ := ZetaSum_aux2a
  apply MeasureTheory.Integrable.bdd_mul (c := c) ?_ ?_
  · apply MeasureTheory.ae_of_all
    convert hc; simp only [← Complex.norm_real]; simp
  · apply integrableOn_Ioi_cpow_iff (by positivity) |>.mpr (by simp [s_re_gt])
  · refine Measurable.add ?_ measurable_const |>.sub (by fun_prop) |>.aestronglyMeasurable
    exact Measurable.comp (by exact fun _ _ ↦ trivial) Int.measurable_floor
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma ZetaSum_aux2 {N : ℕ} (N_pos : 0 < N) {s : ℂ} (s_re_gt : 1 < s.re) :
    ∑' (n : ℕ), 1 / (n + N + 1 : ℂ) ^ s =
    (- N ^ (1 - s)) / (1 - s) - N ^ (-s) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) := by
  have s_ne_zero : s ≠ 0 := fun hs ↦ by linarith [zero_re ▸ hs ▸ s_re_gt]
  have s_ne_one : s ≠ 1 := fun hs ↦ (lt_self_iff_false _).mp <| one_re ▸ hs ▸ s_re_gt
  apply tendsto_nhds_unique (X := ℂ) (Y := ℕ) (l := atTop)
    (f := fun k ↦ ((k : ℂ) ^ (1 - s) - (N : ℂ) ^ (1 - s)) / (1 - s) +
      1 / 2 * (1 / ↑k ^ s) - 1 / 2 * (1 / ↑N ^ s)
      + s * ∫ (x : ℝ) in (N : ℝ)..k, (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)))
    (b := (- N ^ (1 - s)) / (1 - s) - N ^ (-s) / 2
      + s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)))
  · apply Filter.Tendsto.congr'
      (f₁ := fun (k : ℕ) ↦ ∑ n ∈ Finset.Ioc N k, 1 / (n : ℂ) ^ s) (l₁ := atTop)
    · apply Filter.eventually_atTop.mpr
      use N + 1
      intro k hk
      exact ZetaSum_aux1 (a := N) (b := k) s_ne_one s_ne_zero ⟨N_pos, hk⟩
    · exact ZetaSum_aux3 s_re_gt
  · apply (Tendsto.sub ?_ ?_).add (Tendsto.const_mul _ ?_)
    · rw [(by ring : -↑N ^ (1 - s) / (1 - s) = (0 - ↑N ^ (1 - s)) / (1 - s) + 0)]
      apply cpow_tendsto s_re_gt |>.sub_const _ |>.div_const _ |>.add
      simp_rw [mul_comm_div, one_mul, one_div, (by congr; ring : 𝓝 (0 : ℂ) = 𝓝 ((0 : ℂ) / 2))]
      apply Tendsto.div_const <| cpow_inv_tendsto (by positivity)
    · simp_rw [mul_comm_div, one_mul, one_div, cpow_neg]; exact tendsto_const_nhds
    · exact MeasureTheory.intervalIntegral_tendsto_integral_Ioi (a := N)
        (b := (fun (n : ℕ) ↦ (n : ℝ)))
        (integrableOn_of_Zeta0_fun N_pos <| by positivity) tendsto_natCast_atTop_atTop
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
open MeasureTheory in
lemma ZetaBnd_aux1b (N : ℕ) (Npos : 1 ≤ N) {σ t : ℝ} (σpos : 0 < σ) :
    ‖∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ ((σ + t * I) + 1)‖
    ≤ N ^ (-σ) / σ := by
  apply le_trans (by apply norm_integral_le_integral_norm)
  apply le_of_tendsto (x := atTop (α := ℝ)) (f := fun (t : ℝ) ↦ ∫ (x : ℝ) in N..t,
    ‖(⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (σ + t * I + 1)‖) ?_ ?_
  · apply intervalIntegral_tendsto_integral_Ioi (μ := volume) (l := atTop) (b := id)
      (f := fun (x : ℝ) ↦ ‖(⌊x⌋ + 1 / 2 - x) / (x : ℂ) ^ (σ + t * I + 1)‖) N ?_ ?_ |>.congr' ?_
    · filter_upwards [Filter.mem_atTop ((N : ℝ))]
      intro u hu
      simp only [id_eq, intervalIntegral.integral_of_le hu, norm_div]
      apply setIntegral_congr_fun (by simp)
      intro x hx; beta_reduce
      iterate 2 (rw [norm_cpow_eq_rpow_re_of_pos (by linarith [hx.1])])
      simp
    · apply IntegrableOn.integrable ?_ |>.norm
      convert! integrableOn_of_Zeta0_fun (s := σ + t * I) Npos (by simp [σpos]) using 1
      simp_rw [div_eq_mul_inv, cpow_neg]
    · exact fun ⦃_⦄ a ↦ a
  · filter_upwards [mem_atTop (N + 1 : ℝ)] with t ht
    have : (N ^ (-σ) - t ^ (-σ)) / σ ≤ N ^ (-σ) / σ :=
      div_le_div_iff_of_pos_right σpos |>.mpr (by simp [Real.rpow_nonneg (by linarith)])
    apply le_trans ?_ this
    convert! ZetaBnd_aux1a (a := N) (b := t) (by positivity) (by linarith) ?_ <;> simp [σpos]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma isOpen_aux : IsOpen {z : ℂ | z ≠ 1 ∧ 0 < z.re} := by
  have hn : IsOpen {z : ℂ | z ≠ (1 : ℂ)} := isOpen_ne
  have hp : IsOpen {z : ℂ | (0 : ℝ) < z.re} :=
    isOpen_lt continuous_const Complex.continuous_re
  exact hn.inter hp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
open MeasureTheory in
lemma integrable_log_over_pow {r : ℝ} (rneg : r < 0) {N : ℕ} (Npos : 0 < N) :
    IntegrableOn (fun (x : ℝ) ↦ ‖x ^ (r - 1)‖ * ‖Real.log x‖) <| Ioi N := by
  apply IntegrableOn.mono_set (hst := Set.Ioi_subset_Ici <| le_refl (N : ℝ))
  apply LocallyIntegrableOn.integrableOn_of_isBigO_atTop (g := fun x ↦ x ^ (r / 2 - 1))
  · apply ContinuousOn.abs ?_ |>.mul ?_ |>.locallyIntegrableOn (by simp)
    · apply ContinuousOn.rpow (by fun_prop) (by fun_prop)
      intro x hx; left; contrapose! Npos with h; exact_mod_cast h ▸ mem_Ici.mp hx
    · apply continuous_id.continuousOn.log ?_ |>.abs
      intro x hx; simp only [id_eq]; contrapose! Npos with h; exact_mod_cast h ▸ mem_Ici.mp hx
  · have := isLittleO_log_rpow_atTop (r := -r / 2) (by linarith) |>.isBigO
    rw [Asymptotics.isBigO_iff_eventually, Filter.eventually_atTop] at this
    obtain ⟨C, hC⟩ := this
    have hh := hC C (by simp)
    rw [Asymptotics.isBigO_atTop_iff_eventually_exists]
    have := Filter.eventually_atTop.mp hh
    obtain ⟨x₀, hx₀ ⟩ := this
    filter_upwards [hh, Filter.mem_atTop x₀, Filter.mem_atTop 1]
    intro x hx x_gt x_pos
    use C
    intro y hy
    simp only [norm_mul, Real.norm_eq_abs, Erdos1057Adapter.rootAbsAbs]
    simp only [Real.norm_eq_abs] at hx
    have y_pos : 0 < y := by linarith
    have : y ^ (r / 2 - 1) = y ^ (r - 1) * y ^ (-r / 2) := by
      rw [← Real.rpow_add y_pos]; ring_nf
    rw [this, abs_mul]
    have y_gt : y ≥ x₀ := by linarith
    have := hx₀ y y_gt
    simp only [Real.norm_eq_abs] at this
    rw [← mul_assoc, mul_comm C, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hbc := this) (a := |y ^ (r - 1)|) (ha := by simp)
  · have := integrableOn_Ioi_rpow_iff (s := r / 2 - 1) (t := N) (by simp [Npos]) |>.mpr
      (by linarith [rneg])
    exact integrableOn_Ioi_iff_integrableAtFilter_atTop_nhdsWithin.mp this |>.1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
open MeasureTheory in
lemma integrableOn_of_Zeta0_fun_log {N : ℕ} (Npos : 0 < N) {s : ℂ} (s_re_gt : 0 < s.re) :
    IntegrableOn (fun (x : ℝ) ↦ (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-(s + 1)) * (-Real.log x)) (Ioi N)
    volume := by
  simp_rw [mul_assoc]
  obtain ⟨c, hc⟩ := ZetaSum_aux2a
  apply Integrable.bdd_mul (c := c) ?_ ?_ ?_
  · simp only [neg_add_rev, mul_neg, add_comm, ← sub_eq_add_neg]
    apply integrable_norm_iff ?_ |>.mp ?_ |>.neg
    · apply ContinuousOn.mul ?_ ?_ |>.aestronglyMeasurable (by simp)
      · intro x hx
        apply ContinuousWithinAt.cpow ?_ continuous_const.continuousWithinAt ?_
        · exact RCLike.continuous_ofReal.continuousWithinAt
        · simp only [ofReal_mem_slitPlane]; linarith [mem_Ioi.mp hx]
      · apply RCLike.continuous_ofReal.continuousOn.comp ?_ (mapsTo_image _ _)
        refine continuous_id.continuousOn.log ?_
        intro x hx; simp only [id_eq]; linarith [mem_Ioi.mp hx]
    · simp only [norm_mul, norm_real]
      have := integrable_log_over_pow (r := -s.re) (by linarith) Npos
      apply IntegrableOn.congr_fun this ?_ (by simp)
      intro x hx
      simp only [mul_eq_mul_right_iff, norm_eq_zero, Real.log_eq_zero]
      left
      have xpos : 0 < x := by linarith [mem_Ioi.mp hx]
      simp [norm_cpow_eq_rpow_re_of_pos xpos, Real.abs_rpow_of_nonneg xpos.le,
        abs_eq_self.mpr xpos.le]
  · apply Measurable.add ?_ measurable_const |>.sub (by fun_prop) |>.aestronglyMeasurable
    exact Measurable.comp (fun _ _ ↦ trivial) Int.measurable_floor
  · apply MeasureTheory.ae_of_all
    convert hc with _ x; simp only [← Complex.norm_real]; simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
open MeasureTheory in
lemma hasDerivAt_Zeta0Integral {N : ℕ} (Npos : 0 < N) {s : ℂ} (hs : s ∈ {s | 0 < s.re}) :
  HasDerivAt (fun z ↦ ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (-z - 1))
    (∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1) * (- Real.log x)) s := by
  simp only [mem_ofPred_eq] at hs
  set f : ℝ → ℂ := fun x ↦ (⌊x⌋ : ℂ) + 1 / 2 - x
  set F : ℂ → ℝ → ℂ := fun s x ↦ (x : ℂ) ^ (- s - 1) * f x
  set F' : ℂ → ℝ → ℂ := fun s x ↦ (x : ℂ) ^ (- s - 1) * (- Real.log x) * f x
  set ε := s.re / 2
  have ε_pos : 0 < ε := by aesop
  set bound : ℝ → ℝ := fun x ↦ |x ^ (- s.re / 2 - 1)| * |Real.log x|
  let μ : Measure ℝ := volume.restrict (Ioi (N : ℝ))
  have hF_meas : ∀ᶠ (z : ℂ) in 𝓝 s, AEStronglyMeasurable (F z) μ := by
    have : {z : ℂ | 0 < z.re} ∈ 𝓝 s := by
      rw [mem_nhds_iff]
      refine ⟨{z | 0 < z.re}, fun ⦃a⦄ a ↦ a, isOpen_lt continuous_const Complex.continuous_re, hs⟩
    filter_upwards [this] with z hz
    convert! integrableOn_of_Zeta0_fun Npos hz |>.aestronglyMeasurable using 1
    simp only [F, f]; ext x; ring_nf
  have hF_int : Integrable (F s) μ := by
    convert! integrableOn_of_Zeta0_fun Npos hs |>.integrable using 1
    simp only [F, f]; ext x; ring_nf
  have hF'_meas : AEStronglyMeasurable (F' s) μ := by
    convert! integrableOn_of_Zeta0_fun_log Npos hs |>.aestronglyMeasurable using 1
    try simp only [F', f]
    all_goals (ext x; ring_nf)
  have hNReal : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have IoiSubIoi1 : (Ioi (N : ℝ)) ⊆ {x | 1 < x} :=
      fun x hx ↦ lt_of_le_of_lt hNReal (mem_Ioi.mp hx)
  have measSetIoi1 : MeasurableSet {x : ℝ | 1 < x} := (isOpen_lt' 1).measurableSet
  have h_bound1 :
    ∀ᵐ (x : ℝ) ∂volume.restrict {x | 1 < x}, ∀ z ∈ Metric.ball s ε, ‖F' z x‖ ≤ bound x := by
    filter_upwards [self_mem_ae_restrict measSetIoi1] with x hx
    intro z hz
    simp only [F', f, bound]
    calc _ = ‖(x : ℂ) ^ (-z - 1)‖ * ‖-(Real.log x)‖ * ‖(⌊x⌋ + 1 / 2 - x)‖ := by
            simp only [mul_neg, one_div, neg_mul, norm_neg, norm_mul, norm_real, Real.norm_eq_abs,
              ← (by simp : (((⌊x⌋ + 2⁻¹ - x) : ℝ) : ℂ) = (⌊x⌋ : ℂ) + 2⁻¹ - ↑x),
              Complex.norm_real]
         _ = ‖x ^ (-z.re - 1)‖ * ‖-(Real.log x)‖ * ‖(⌊x⌋ + 1 / 2 - x)‖ := ?_
         _ = |x ^ (-z.re - 1)| * |(Real.log x)| * |(⌊x⌋ + 1 / 2 - x)| := by simp
         _ ≤ _ := ?_
    · congr! 2
      simp only [Real.norm_eq_abs, norm_cpow_eq_rpow_re_of_pos (by linarith),
        sub_re, neg_re, one_re]
      apply abs_eq_self.mpr ?_ |>.symm
      positivity
    · rw [mul_comm, ← mul_assoc]
      apply mul_le_mul_of_nonneg_right ?_ <| abs_nonneg _
      simp only [Metric.mem_ball, ε, Complex.dist_eq] at hz
      apply le_trans (b := 1 * |x ^ (-z.re - 1)|)
      · apply mul_le_mul_of_nonneg_right (le_trans (ZetaSum_aux1_3 _) (by norm_num)) <| abs_nonneg _
      · simp_rw [one_mul, Real.abs_rpow_of_nonneg (by linarith : 0 ≤ x)]
        apply Real.rpow_le_rpow_of_exponent_le <| le_abs.mpr (by left; exact hx.le)
        have := abs_le.mp <| le_trans (abs_re_le_norm (z-s)) hz.le
        simp only [sub_re, neg_le_sub_iff_le_add, tsub_le_iff_right] at this
        linarith [this.1]
  have h_bound : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball s ε, ‖F' z x‖ ≤ bound x := by
    apply ae_restrict_of_ae_restrict_of_subset IoiSubIoi1
    exact h_bound1
  have bound_integrable : Integrable bound μ := by
    simp only [bound]
    convert! integrable_log_over_pow (r := -s.re / 2) (by linarith) Npos using 0
  have h_diff : ∀ᵐ x ∂μ, ∀ z ∈ Metric.ball s ε, HasDerivAt (fun w ↦ F w x) (F' z x) z := by
    simp only [F, F', f]
    apply ae_restrict_of_ae_restrict_of_subset IoiSubIoi1
    filter_upwards [h_bound1, self_mem_ae_restrict measSetIoi1] with x _ one_lt_x
    intro z hz
    convert! HasDerivAt.mul_const (c := fun (w : ℂ) ↦ (x : ℂ) ^ (-w-1))
      (c' := (x : ℂ) ^ (-z-1) * -Real.log x) (d := (⌊x⌋ : ℝ) + 1 / 2 - x) ?_ using 1
    convert! HasDerivAt.comp (h := fun w ↦ -w-1) (h' := -1) (h₂ := fun w ↦ x ^ w)
      (h₂' := x ^ (-z-1) * Real.log x) (x := z) ?_ ?_ using 0
    · simp only [mul_neg, mul_one]; congr! 2
    · convert! HasDerivAt.const_cpow (c := (x : ℂ)) (f := fun w ↦ w) (f' := 1) (x := -z-1)
        (hasDerivAt_id _) ?_ using 1
      · simp only [mul_one, mul_eq_mul_left_iff, cpow_eq_zero_iff, ofReal_eq_zero, ne_eq]
        left
        rw [Complex.ofReal_log]
        linarith
      · right
        intro h
        simp only [Metric.mem_ball, ε, Complex.dist_eq,
          neg_eq_iff_eq_neg.mp <| sub_eq_zero.mp h] at hz
        have := (abs_le.mp <| le_trans (abs_re_le_norm (-1-s)) hz.le).1
        simp only [sub_re, neg_re, one_re, neg_le_sub_iff_le_add, le_neg_add_iff_add_le] at this
        linarith
    · apply hasDerivAt_id _ |>.neg |>.sub_const
  convert! (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := F') (x₀ := s)
    (s := Metric.ball s ε) (bound := bound) (μ := μ) (Metric.ball_mem_nhds s ε_pos)
    hF_meas hF_int hF'_meas h_bound bound_integrable h_diff).2 using 3
  · ext a; simp only [one_div, F, f]; ring_nf
  · simp only [one_div, mul_neg, neg_mul, neg_inj, F', f]; ring_nf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ζ₀' (N : ℕ) (s : ℂ) : ℂ :=
    ∑ n ∈ Finset.range (N + 1), -1 / (n : ℂ) ^ s * Real.log n +
    (-N ^ (1 - s) / (1 - s) ^ 2 + Real.log N * N ^ (1 - s) / (1 - s)) +
    Real.log N * N ^ (-s) / 2 +
    (1 * (∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1)) +
    s * ∫ x in Ioi (N : ℝ), (⌊x⌋ + 1 / 2 - x) * (x : ℂ) ^ (- s - 1) * (- Real.log x))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma HasDerivAt_neg_cpow_over2 {N : ℕ} (Npos : 0 < N) (s : ℂ) :
    HasDerivAt (fun x : ℂ ↦ -(N : ℂ) ^ (-x) / 2) (-((- Real.log N) * (N : ℂ) ^ (-s)) / 2) s := by
  convert! hasDerivAt_neg' s |>.const_cpow (c := N) (by aesop) |>.neg |>.div_const _ using 1
  simp [mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma HasDerivAt_cpow_over_var (N : ℕ) {z : ℂ} (z_ne_zero : z ≠ 0) :
    HasDerivAt (fun z ↦ -(N : ℂ) ^ z / z)
      (((N : ℂ) ^ z / z ^ 2) - (Real.log N * N ^ z / z)) z := by
  simp_rw [div_eq_mul_inv]
  convert! HasDerivAt.mul (x := z) (c := fun z : ℂ ↦ - (N : ℂ) ^ z) (d := fun z : ℂ ↦ z⁻¹)
    (c' := - (N : ℂ) ^ z * (Real.log N : ℂ))
    (d' := - (z ^ 2)⁻¹) ?_ ?_ using 1
  · simp only [natCast_log, neg_mul, mul_neg, neg_neg]
    ring_nf
  · simp only [natCast_log, neg_mul]
    apply HasDerivAt.neg
    convert! HasDerivAt.const_cpow (c := (N : ℂ)) (f := id) (f' := 1) (x := z) (hasDerivAt_id z)
      (by simp [z_ne_zero]) using 1
    simp only [id_eq, mul_one]
  · exact hasDerivAt_inv z_ne_zero
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma HasDerivAtZeta0 {N : ℕ} (Npos : 0 < N) {s : ℂ} (reS_pos : 0 < s.re) (s_ne_one : s ≠ 1) :
    HasDerivAt (riemannZeta0 N) (ζ₀' N s) s := by
  unfold riemannZeta0 ζ₀'
  apply HasDerivAt.fun_sum ?_ |>.add ?_ |>.add ?_ |>.add ?_
  · intro n _
    convert! hasDerivAt_neg' s |>.const_cpow (c := n) (by aesop) using 1
    all_goals (ring_nf; simp [cpow_neg])
  · convert! HasDerivAt.comp (h₂ := fun z ↦ -(N : ℂ) ^ z / z) (h := fun z ↦ 1 - z) (h' := -1)
      (h₂' := ((N : ℂ) ^ (1 - s) / (1 - s) ^ 2 - Real.log (N : ℝ) * (N : ℂ) ^ (1 - s) / (1 - s)))
      (x := s) ?_ ?_ using 1
    · ring_nf
    · exact HasDerivAt_cpow_over_var N (by rw [sub_ne_zero]; exact s_ne_one.symm)
    · convert! hasDerivAt_const s _ |>.sub (hasDerivAt_id _) using 1; simp
  · convert! HasDerivAt_neg_cpow_over2 Npos s using 1; simp only [natCast_log, neg_mul, neg_neg]
  · simp_rw [div_cpow_eq_cpow_neg, neg_add, ← sub_eq_add_neg]
    convert! hasDerivAt_id s |>.mul <| hasDerivAt_Zeta0Integral Npos reS_pos using 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma HolomorphicOn_riemannZeta0 {N : ℕ} (N_pos : 0 < N) :
    HolomorphicOn (riemannZeta0 N) {s : ℂ | s ≠ 1 ∧ 0 < s.re} :=
  fun _ ⟨hs₁, hs₂⟩ ↦ (HasDerivAtZeta0 N_pos hs₂ hs₁).differentiableAt.differentiableWithinAt
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma HolomorphicOn_riemannZeta :
    HolomorphicOn riemannZeta {s : ℂ | s ≠ 1} := by
  intro z hz
  simp only [mem_ofPred_eq] at hz
  exact (differentiableAt_riemannZeta hz).differentiableWithinAt
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma isPathConnected_aux : IsPathConnected {z : ℂ | z ≠ 1 ∧ 0 < z.re} := by
  use (2 : ℂ)
  constructor
  · simp
  intro w hw; simp only [ne_eq, mem_ofPred_eq] at hw
  by_cases w_im : w.im = 0
  · apply JoinedIn.trans (y := 1 + I)
    · let f : ℝ → ℂ := fun t ↦ (1 + I) * t + 2 * (1 - t)
      have cont : Continuous f := by continuity
      apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
      simp only [unitInterval, ne_eq, image_subset_iff, preimage_ofPred_eq, add_re, mul_re, one_re,
        I_re, add_zero, ofReal_re, one_mul, add_im, one_im, I_im, zero_add, ofReal_im, mul_zero,
        sub_zero, re_ofNat, sub_re, im_ofNat, sub_im, sub_self, f]
      intro x hx; simp only [mem_Icc] at hx
      refine ⟨?_, by linarith⟩
      intro h
      rw [Complex.ext_iff] at h; simp [(by apply And.right; simpa [w_im] using h : x = 0)] at h
    · let f : ℝ → ℂ := fun t ↦ w * t + (1 + I) * (1 - t)
      have cont : Continuous f := by continuity
      apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
      simp only [unitInterval, ne_eq, image_subset_iff, preimage_ofPred_eq, add_re, mul_re,
        ofReal_re, ofReal_im, mul_zero, sub_zero, one_re, I_re, add_zero, sub_re, one_mul, add_im,
        one_im, I_im, zero_add, sub_im, sub_self, f]
      intro x hx; simp only [mem_Icc] at hx
      simp only [mem_ofPred_eq]
      constructor
      · intro h
        refine hw.1 ?_
        rw [Complex.ext_iff] at h
        have : x = 1 := by linarith [(by apply And.right; simpa [w_im] using h : 1 - x = 0)]
        rw [Complex.ext_iff, one_re, one_im]; exact ⟨by simpa [this, w_im] using h, w_im⟩
      · by_cases hxx : x = 0
        · simp only [hxx]; linarith
        · have : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hxx)
          have : 0 ≤ 1 - x := by linarith
          have := hw.2
          positivity
  · let f : ℝ → ℂ := fun t ↦ w * t + 2 * (1 - t)
    have cont : Continuous f := by continuity
    apply JoinedIn.ofLine cont.continuousOn (by simp [f]) (by simp [f])
    simp only [unitInterval, ne_eq, image_subset_iff, preimage_ofPred_eq, add_re, mul_re, ofReal_re,
      ofReal_im, mul_zero, sub_zero, re_ofNat, sub_re, one_re, im_ofNat, sub_im, one_im, sub_self,
      f]
    intro x hx; simp only [mem_Icc] at hx
    constructor
    · intro h
      rw [Complex.ext_iff] at h;
      simp [(by apply And.right; simpa [w_im] using h : x = 0)] at h
    · by_cases hxx : x = 0
      · simp only [hxx]; linarith
      · have : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hxx)
        have : 0 ≤ 1 - x := by linarith
        have := hw.2
        positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma Zeta0EqZeta {N : ℕ} (N_pos : 0 < N) {s : ℂ} (reS_pos : 0 < s.re) (s_ne_one : s ≠ 1) :
    riemannZeta0 N s = riemannZeta s := by
  let f := riemannZeta
  let g := riemannZeta0 N
  let U := {z : ℂ | z ≠ 1 ∧ 0 < z.re}
  have f_an : AnalyticOnNhd ℂ f U := by
    apply (HolomorphicOn_riemannZeta.analyticOnNhd isOpen_ne).mono
    simp only [ne_eq, ofPred_subset_ofPred, and_imp, U]
    exact fun a ha _ ↦ ha
  have g_an : AnalyticOnNhd ℂ g U := (HolomorphicOn_riemannZeta0 N_pos).analyticOnNhd isOpen_aux
  have preconU : IsPreconnected U := by
    apply IsConnected.isPreconnected
    apply (IsOpen.isConnected_iff_isPathConnected isOpen_aux).mpr isPathConnected_aux
  have h2 : (2 : ℂ) ∈ U := by simp [U]
  have s_mem : s ∈ U := by simp [U, reS_pos, s_ne_one]
  convert (AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq f_an g_an preconU h2 ?_ s_mem).symm
  have u_mem : {z : ℂ | 1 < z.re} ∈ 𝓝 (2 : ℂ) := by
    apply mem_nhds_iff.mpr
    use {z : ℂ | 1 < z.re}
    simp only [ofPred_subset_ofPred, imp_self, forall_const, mem_ofPred_eq, re_ofNat,
      Nat.one_lt_ofNat, and_true, true_and]
    exact isOpen_lt (by continuity) (by continuity)
  filter_upwards [u_mem]
  intro z hz
  simp only [f,g, zeta_eq_tsum_one_div_nat_cpow hz, riemannZeta0_apply]
  nth_rewrite 2 [neg_div]
  rw [← sub_eq_add_neg, ← ZetaSum_aux2 N_pos hz,
    ← (summable_one_div_nat_cpow.mpr hz).sum_add_tsum_nat_add (N + 1)]
  norm_cast
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
lemma DerivUpperBnd_aux7_1 {x σ t : ℝ} (hx : 1 ≤ x) :
    let s := ↑σ + ↑t * I;
    ‖(↑⌊x⌋ + 1 / 2 - ↑x) * (x : ℂ) ^ (-s - 1) * -↑x.log‖ = |(↑⌊x⌋ + 1 / 2 - x)| * x ^ (-σ - 1) * x.log := by
  have xpos : 0 < x := lt_of_lt_of_le (by norm_num) hx
  have : ‖(x.log : ℂ)‖ = x.log := Complex.norm_of_nonneg <| Real.log_nonneg hx
  simp [← norm_real, this, Complex.norm_cpow_eq_rpow_re_of_pos xpos, ← Real.norm_eq_abs, ← ofReal_ofNat,
    ← ofReal_inv, ← ofReal_add, ← ofReal_sub, ← ofReal_intCast, one_div]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem summable_complex_then_summable_real_part (f : ℕ → ℂ)
    (h : Summable f) : Summable (fun n ↦ (f n).re) := by
  rcases h with ⟨s, hs⟩
  exact ⟨s.re,  hasSum_re hs⟩
open ArithmeticFunction (vonMangoldt)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
open scoped ComplexOrder in
theorem dlog_riemannZeta_bdd_on_vertical_lines_generalized
    (σ₀ σ₁ t : ℝ) (σ₀_gt_one : 1 < σ₀) (σ₀_lt_σ₁ : σ₀ ≤ σ₁) :
    ‖(- (deriv riemannZeta) (σ₁ + t * I) / riemannZeta (σ₁ + t * I))‖ ≤ ‖(deriv riemannZeta) σ₀ / riemannZeta σ₀‖ := by
  let s₁ := σ₁ + t * I
  have s₁_re_eq_sigma : s₁.re = σ₁ := by
    rw [add_re, ofReal_re, mul_I_re, ofReal_im]
    ring
  have s₀_re_eq_sigma : (↑σ₀ : ℂ).re = σ₀ := by
    rw [ofReal_re]
  let s₀ := σ₀
  have σ₁_gt_one : 1 < σ₁ := by exact lt_of_le_of_lt' σ₀_lt_σ₁ σ₀_gt_one
  have s₀_gt_one : 1 < (↑σ₀ : ℂ).re := by exact σ₀_gt_one
  have s₁_re_geq_one : 1 < s₁.re := by exact lt_of_lt_of_eq σ₁_gt_one (id (Eq.symm s₁_re_eq_sigma))
  rw [← (ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div s₁_re_geq_one)]
  unfold LSeries
  have summable_von_mangoldt_at_σ₀ : Summable (fun i ↦ LSeries.term (fun n ↦ ↑(ArithmeticFunction.vonMangoldt n)) σ₀ i) := by
    exact ArithmeticFunction.LSeriesSummable_vonMangoldt σ₀_gt_one
  have summable_re_von_mangoldt_at_σ₀ :
      Summable (fun i ↦ (LSeries.term (fun n ↦ ↑(ArithmeticFunction.vonMangoldt n)) σ₀ i).re) := by
    exact summable_complex_then_summable_real_part (LSeries.term (fun n ↦ ↑(ArithmeticFunction.vonMangoldt n)) σ₀)
      summable_von_mangoldt_at_σ₀
  have summable_abs_value : Summable (fun i ↦ ‖LSeries.term (fun n ↦ ↑(ArithmeticFunction.vonMangoldt n)) s₁ i‖) := by
    rw [summable_norm_iff]
    exact ArithmeticFunction.LSeriesSummable_vonMangoldt s₁_re_geq_one
  apply le_trans <| norm_tsum_le_tsum_norm summable_abs_value
  rw [← norm_neg, ← neg_div, ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div s₀_gt_one]
  unfold LSeries
  rw [← re_eq_norm.mpr, re_tsum summable_von_mangoldt_at_σ₀]
  · apply Summable.tsum_mono summable_abs_value summable_re_von_mangoldt_at_σ₀
    intro n
    beta_reduce
    apply le_trans <| LSeries.norm_term_le_of_re_le_re (s := σ₀) _ _ _
    · rw [re_eq_norm.mpr]
      apply LSeries.term_nonneg
      exact_mod_cast ArithmeticFunction.vonMangoldt_nonneg
    · rwa [s₁_re_eq_sigma, s₀_re_eq_sigma]
  · apply tsum_nonneg
    intro n
    apply LSeries.term_nonneg
    exact_mod_cast ArithmeticFunction.vonMangoldt_nonneg
end
section
namespace Bounty
open Finset Filter Real MeasureTheory
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exponential_prime_band_harmonic_uniform_error
    {a ε : ℝ} (ha : 0 < a) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ u v : ℝ, a ≤ u → u ≤ v →
      |primeBandHarmonic (exp (u*L)) (exp (v*L))-log (v/u)| < ε := by
  have hr := Metric.tendsto_nhds.mp Mertens.prime_reciprocal_error_tendsto
    (ε/2) (by positivity)
  obtain ⟨X, hX⟩ := eventually_atTop.mp hr
  have he : Tendsto (fun L : ℝ => exp (a*L)) atTop atTop :=
    tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop ha)
  filter_upwards [eventually_gt_atTop (0 : ℝ), he.eventually_ge_atTop X] with L hL hLX
  intro u v hau huv
  have hu := ha.trans_le hau
  have hv := hu.trans_le huv
  have hxu := hLX.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hau hL.le))
  have hxv := hxu.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right huv hL.le))
  have hU := hX (exp (u*L)) hxu
  have hV := hX (exp (v*L)) hxv
  rw [Real.dist_eq] at hU hV
  rw [prime_band_harmonic_eq_prefix_sub (exp_pos _).le
    (exp_le_exp.mpr (mul_le_mul_of_nonneg_right huv hL.le))]
  have heq : primeBandHarmonic 0 (exp (v*L)) -
      primeBandHarmonic 0 (exp (u*L)) - log (v/u) =
      ((∑ p ∈ (Ioc 0 ⌊exp (v*L)⌋₊).filter Nat.Prime, 1/(p:ℝ)) -
        log (log (exp (v*L))) - Mertens.M) -
      ((∑ p ∈ (Ioc 0 ⌊exp (u*L)⌋₊).filter Nat.Prime, 1/(p:ℝ)) -
        log (log (exp (u*L))) - Mertens.M) := by
    simp only [primeBandHarmonic, primeBand, Nat.floor_zero, log_exp,
      log_mul hv.ne' hL.ne', log_mul hu.ne' hL.ne', log_div hv.ne' hu.ne']
    ring
  rw [heq]
  exact (abs_sub _ _).trans_lt (by linarith)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_uniform_reciprocal_grid_oscillation
    {a b c d : ℝ} (hab : a < b) (F : ℝ × ℝ → ℝ)
    (hF : ContinuousOn F ((Set.Icc c d) ×ˢ (Set.Icc a b)))
    {η : ℝ} (hη : 0 < η) :
    ∃ N : ℕ, 0 < N ∧ ∀ w ∈ Set.Icc c d, ∀ u v : ℝ,
      a ≤ u → u ≤ v → v ≤ b → ∀ i : ℕ, i < N →
        ∀ x ∈ Set.Icc (reciprocalGrid u v N i) (reciprocalGrid u v N (i+1)),
          |F (w,x)-F (w,reciprocalGrid u v N i)| ≤ η := by
  have hu := (isCompact_Icc.prod isCompact_Icc).uniformContinuousOn_of_continuous hF
  obtain ⟨δ, hδ, hclose⟩ := Metric.uniformContinuousOn_iff_le.mp hu η hη
  obtain ⟨N, hN⟩ := exists_nat_gt ((b-a)/δ)
  have hN0 : 0 < N := by
    have hpos : (0 : ℝ) < N := (div_pos (sub_pos.mpr hab) hδ).trans hN
    exact_mod_cast hpos
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
  have hstep : (b-a)/(N : ℝ) ≤ δ := by
    apply (div_le_iff₀ hNr).mpr
    have h := (div_lt_iff₀ hδ).mp hN
    nlinarith
  refine ⟨N, hN0, ?_⟩
  intro w hw u v hau huv hvb i hi x hx
  have hiN := reciprocal_grid_mem huv hN0 hi.le
  have hi1N := reciprocal_grid_mem huv hN0 (Nat.succ_le_of_lt hi)
  have hleft : reciprocalGrid u v N i ∈ Set.Icc a b :=
    ⟨hau.trans hiN.1, hiN.2.trans hvb⟩
  have hxmem : x ∈ Set.Icc a b :=
    ⟨hleft.1.trans hx.1, hx.2.trans (hi1N.2.trans hvb)⟩
  have hd : dist (w,x) (w,reciprocalGrid u v N i) ≤ δ := by
    simp only [Prod.dist_eq, dist_self, max_eq_right (dist_nonneg)]
    rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hx.1)]
    calc
      _ ≤ reciprocalGrid u v N (i+1)-reciprocalGrid u v N i := sub_le_sub_right hx.2 _
      _ = (v-u)/(N : ℝ) := reciprocal_grid_step u v N i
      _ ≤ (b-a)/(N : ℝ) := div_le_div_of_nonneg_right (by linarith) hNr.le
      _ ≤ δ := hstep
  simpa only [Real.dist_eq] using hclose (w,x) ⟨hw,hxmem⟩
    (w,reciprocalGrid u v N i) ⟨hw,hleft⟩ hd
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exponential_prime_band_harmonic_mono
    {a b u v L : ℝ} (hL : 0 ≤ L) (hau : a ≤ u) (hvb : v ≤ b) :
    primeBandHarmonic (exp (u*L)) (exp (v*L)) ≤
      primeBandHarmonic (exp (a*L)) (exp (b*L)) := by
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    obtain ⟨hp, hpu, hpv⟩ := (mem_primeBand_iff (exp_pos _).le (exp_pos _).le p).mp hp
    exact (mem_primeBand_iff (exp_pos _).le (exp_pos _).le p).mpr ⟨hp,
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hau hL)).trans_lt hpu,
      hpv.trans (exp_le_exp.mpr (mul_le_mul_of_nonneg_right hvb hL))⟩
  · intro p hp hpn
    positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reciprocal_grid_sample_uniform_error
    (f : ℝ → ℝ) {a u v L C δ : ℝ} (hau : a ≤ u) (huv : u ≤ v)
    (hC : 0 ≤ C) {N : ℕ} (hN : 0 < N)
    (hbound : ∀ t ∈ Set.Icc u v, |f t| ≤ C)
    (herr : ∀ x y : ℝ, a ≤ x → x ≤ y →
      |primeBandHarmonic (exp (x*L)) (exp (y*L))-log (y/x)| ≤ δ) :
    |(∑ i ∈ range N, f (reciprocalGrid u v N i) *
        primeBandHarmonic (exp (reciprocalGrid u v N i*L))
          (exp (reciprocalGrid u v N (i+1)*L))) -
      (∑ i ∈ range N, f (reciprocalGrid u v N i) *
        log (reciprocalGrid u v N (i+1)/reciprocalGrid u v N i))| ≤
      (N : ℝ)*C*δ := by
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ i ∈ range N, |f (reciprocalGrid u v N i) *
        primeBandHarmonic (exp (reciprocalGrid u v N i*L))
          (exp (reciprocalGrid u v N (i+1)*L)) -
      f (reciprocalGrid u v N i)*
        log (reciprocalGrid u v N (i+1)/reciprocalGrid u v N i)| := abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ range N, C*δ := by
      apply sum_le_sum
      intro i hi
      rw [← mul_sub, abs_mul]
      exact mul_le_mul (hbound _ (reciprocal_grid_mem huv hN (mem_range.mp hi).le))
        (herr _ _ (hau.trans (reciprocal_grid_mem huv hN (mem_range.mp hi).le).1)
          (reciprocal_grid_monotone huv N (Nat.le_succ i))) (abs_nonneg _) hC
    _ = _ := by simp [mul_assoc]
end Bounty
end
end
