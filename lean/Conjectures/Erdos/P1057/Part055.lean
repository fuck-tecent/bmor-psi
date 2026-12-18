import Conjectures.Erdos.P1057.Part054

universe u uA uE uF uG uJ uK uP uX uY v w z

section
section
open Finset
open scoped Classical
namespace Bounty
section
variable {I S G : Type*} [Fintype I] [Fintype S] [Fintype G]
    [DecidableEq S] [DecidableEq G]
    {Ps : S → Finset ℕ} {P : G → Finset ℕ} {J ell B : ℕ}
    [∀ p : PhysicalPrime Ps, NeZero p.2.val] [∀ g (p : P g), NeZero p.val]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedGatedCleanPatternAction
    (initial : ∀ g, Finset (P g)) (V : G → ℝ) (b : ∀ g, P g → ℝ)
    (C : I → G → Finset (Fin J)) (ζ θ ρ : ℝ) (k : ℤ)
    (K : ∀ i, RepeatedBigLists P J ell → RepeatedBigLists P J ell →
      PhysicalAuxLabels P (C i) → ℂ)
    (Vs : S → ℝ) (q : ℝ)
    (sourceGate targetGate f : PhysicalSmallBigState Ps J ell
      (CleanFullMemoryState P J ell B) → ℂ)
    (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B)) : ℂ :=
  ∑ i, physicalMixedGatedCleanAction initial V b (C i) ζ θ ρ k (K i)
    Vs q sourceGate targetGate f s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_gated_clean_pattern_pairing
    (initial : ∀ g, Finset (P g)) (V : G → ℝ) (b : ∀ g, P g → ℝ)
    (C : I → G → Finset (Fin J)) (ζ θ ρ : ℝ) (k : ℤ)
    (K : ∀ i, RepeatedBigLists P J ell → RepeatedBigLists P J ell →
      PhysicalAuxLabels P (C i) → ℂ)
    (Vs : S → ℝ) (hVs : ∀ s, 0 < Vs s) (q : ℝ)
    (W : CleanFullMemoryState P J ell B → ℝ)
    (smallAux : PhysicalAuxLabels Ps (fun _ => (∅ : Finset (Fin J))))
    (sourceGate targetGate u f : PhysicalSmallBigState Ps J ell
      (CleanFullMemoryState P J ell B) → ℂ) :
    (∑ s, (physicalSmallBigMeasure Vs W s : ℂ) * (starRingEnd ℂ) (u s) *
      physicalMixedGatedCleanPatternAction initial V b C ζ θ ρ k K Vs q
        sourceGate targetGate f s) =
      ∑ d, ∑ r, ∑ x, (W x : ℂ) *
        (starRingEnd ℂ) (physicalSmallBigCondition Vs q (fun s => sourceGate s * u s) d x r) *
        (∑ i, physicalMixedCleanInitialAction initial V b (C i) ζ θ ρ k (K i) d
          (physicalSmallBigCondition Vs q (fun s => targetGate s * f s) d) x r) := by
  simp only [physicalMixedGatedCleanPatternAction, mul_sum]
  rw [sum_comm]
  simp_rw [physical_mixed_gated_clean_pairing initial V b _ ζ θ ρ k _
    Vs hVs q W smallAux sourceGate targetGate u f]
  rw [sum_comm]
  apply sum_congr rfl
  intro d _
  rw [sum_comm]
  apply sum_congr rfl
  intro r _
  exact sum_comm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [DecidableEq S] [∀ p : PhysicalPrime Ps, NeZero p.2.val] in
theorem physical_mixed_clean_pattern_projected_reencode
    (initial : ∀ g, Finset (P g)) (V : G → ℝ) (b : ∀ g, P g → ℝ)
    (C : I → G → Finset (Fin J)) (ζ θ ρ : ℝ) (k : ℤ)
    (K : ∀ i, RepeatedBigLists P J ell → RepeatedBigLists P J ell →
      PhysicalAuxLabels P (C i) → ℂ)
    (d : PhysicalSharedLists Ps J)
    (f : CleanFullMemoryState P J ell B → PhysicalResidues Ps → ℂ)
    (hf : ∀ r, ProductMemorySymmetric (fun x => f x r))
    (hPs : ∀ s p, p ∈ Ps s → 0 < p) (hP : ∀ g p, p ∈ P g → 0 < p) :
    cleanFullMemoryActiveMap (fun x r =>
      ∑ i, physicalMixedCleanInitialAction initial V b (C i) ζ θ ρ k (K i) d
        (cleanFullMemoryActiveMap f) x r) =
    cleanFullMemoryActiveMap (cleanFullMemoryInitialPatternEventAction initial V b C ζ θ ρ k
      (fun i => canonicalMixedEdgeD (C i) d) K d (cleanFullMemoryActiveMap f)) := by
  funext x r
  have hs (F : I → CleanFullMemoryState P J ell B → PhysicalResidues Ps → ℂ) :
      cleanFullMemoryActiveMap (fun y rs => ∑ i, F i y rs) x r =
        ∑ i, cleanFullMemoryActiveMap (F i) x r := by
    simp only [cleanFullMemoryActiveMap, fullActiveAverage, mul_sum]
    exact sum_comm
  rw [hs]
  change _ = cleanFullMemoryActiveMap (fun y rs =>
    ∑ i, cleanFullMemoryInitialEventAction initial V b (C i) ζ θ ρ k
      (canonicalMixedEdgeD (C i) d) (K i) d (cleanFullMemoryActiveMap f) y rs) x r
  rw [hs]
  apply sum_congr rfl
  intro i _
  exact congrFun (congrFun (physical_mixed_clean_initial_projected_reencode initial V b
    (C i) ζ θ ρ k (K i) d f hf hPs hP) x) r
end
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_joint_average_sum
    {I S G : Type*} [Fintype I] [Fintype S] [DecidableEq S]
    [Fintype G] [DecidableEq G] {Ps : S → Finset ℕ} {P Z : G → Type*}
    {J ell B : ℕ} {M : G → ℕ}
    (F : I → PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P Z M B) → ℂ) :
    physicalSmallBigJointAverage (∑ i, F i) = ∑ i, physicalSmallBigJointAverage (F i) := by
  funext s
  rw [physical_small_big_joint_average_eq_sum]
  simp only [Finset.sum_apply, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  exact (physical_small_big_joint_average_eq_sum (F i) s).symm
section
variable {S G : Type} [Fintype S] [Fintype G] [DecidableEq G]
  {Ps : S → Finset ℕ} {P : G → Finset ℕ} {J ell B : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedRepeatedLabels (C : G → Finset (Fin J))
    (x : CleanFullMemoryState P J ell B) : RepeatedBigLists P J ell :=
  fun g j => (x g).1 ((physicalFullSlotIndex (C g)).symm j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedCoefficientTarget (C : G → Finset (Fin J)) (k : ℤ)
    (a : PhysicalAuxLabels P C)
    (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B))
    (e : PhysicalMixedCoefficientEvent C k a s) :
    PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B) :=
  physicalSmallBigTarget (PhysicalSmallBigFullEvent (fun g (p : P g) => p.val)
    (fun g => physicalFullSharedIndices (ell := ell) (C g)) B
    (fun d c g => physicalMixedEdgeDelta C k d c a g)
    (fun d c g => physicalMixedEdgeD C d c a g))
    (physicalSmallBigFullTarget (fun g (p : P g) => p.val)
      (fun g => physicalFullSharedIndices (ell := ell) (C g)) B
      (fun d c g => physicalMixedEdgeDelta C k d c a g)
      (fun d c g => physicalMixedEdgeD C d c a g))
    (fun x => physicalMixedBigStep C k
      (productActiveMemorySplit (fun g => physicalFullSharedIndices (ell := ell) (C g)) B x).1 a) s e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedPrimePatternAction
    (V : G → ℝ) (baseline : ∀ g, P g → ℝ) (ρ : ℝ) (Vs : S → ℝ) (q : ℝ)
    (probes : G → Finset (Fin J)) (r t : Finset G) (hrt : Disjoint r t)
    (Q : ℕ) (h ξ : ℝ) (k : ℤ) (initial : ∀ g, Finset (P g))
    (φ : ∀ i : RepeatedBigPrimePatternIndex (ell := ell) probes r t,
      ∀ a (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B)),
        PhysicalMixedCoefficientEvent (repeatedBigPrimePatternCut probes r t i) k a s → ℂ)
    (f : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B) → ℂ) :=
  let kept := fun U : Finset (RepeatedBigFlatIndex G J ell) => primeProductRetainedCells
    (fun j : U => P j.val.1) (fun j => V j.val.1) h ξ
  ∑ i : RepeatedBigPrimePatternIndex (ell := ell) probes r t,
    physicalMixedCoefficientAction (repeatedBigPrimePatternCut probes r t i) k V baseline ρ Vs q initial
      (fun a s e => repeatedBigPrimePatternWeight probes r t i *
        repeatedBigPrimePatternKernel P V probes r t hrt Q h kept i
          (physicalMixedRepeatedLabels (repeatedBigPrimePatternCut probes r t i) s.2)
          (physicalMixedRepeatedLabels (repeatedBigPrimePatternCut probes r t i)
            (physicalMixedCoefficientTarget (repeatedBigPrimePatternCut probes r t i) k a s e).2) a *
        φ i a s e) f
end
end Bounty
end
section
open Finset Classical
namespace Bounty
section
variable {S G : Type} [Fintype S] [Fintype G] [dG : DecidableEq G]
  {Ps : S → Finset ℕ} {P : G → Finset ℕ}
  [∀ g (p : P g), NeZero p.val] {J ell B : ℕ}
  (C : G → Finset (Fin J)) (k : ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedCoefficientReindex
    (a : PhysicalAuxLabels P C)
    (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B))
    (τ : ∀ g, Equiv.Perm (Fin (s.2 g).2.1.val)) :=
  physicalSmallBigEventMemoryReindex (fun g (p : P g) => p.val)
    (fun g => physicalFullSharedIndices (ell := ell) (C g)) B
    (fun d c g => physicalMixedEdgeDelta C k d c a g)
    (fun d c g => physicalMixedEdgeD C d c a g) s τ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedCoefficientObservablePhase
    (a : PhysicalAuxLabels P C)
    (Φ : PhysicalBareResidueState Ps J ell → PhysicalBareResidueState Ps J ell →
      (∀ g, Fin (J + ell) → P g) → (∀ g, Fin (J + ell) → P g) →
      (∀ g, EdgeDrawObservation (P g) (physicalFullSharedIndices (ell := ell) (C g))ᶜ.card) → ℂ) :=
  physicalSmallBigObservablePhase (fun g (p : P g) => p.val)
    (fun g => physicalFullSharedIndices (ell := ell) (C g)) B
    (fun d c g => physicalMixedEdgeDelta C k d c a g)
    (fun d c g => physicalMixedEdgeD C d c a g)
    (fun c => physicalMixedBigStep C k c a) Φ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit dG in
theorem physical_mixed_coefficient_observable_reindex
    (a : PhysicalAuxLabels P C)
    (Φ : PhysicalBareResidueState Ps J ell → PhysicalBareResidueState Ps J ell →
      (∀ g, Fin (J + ell) → P g) → (∀ g, Fin (J + ell) → P g) →
      (∀ g, EdgeDrawObservation (P g) (physicalFullSharedIndices (ell := ell) (C g))ᶜ.card) → ℂ)
    (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B))
    (τ : ∀ g, Equiv.Perm (Fin (s.2 g).2.1.val)) (e : PhysicalMixedCoefficientEvent C k a s) :
    physicalMixedCoefficientObservablePhase C k a Φ (s.1, productMemoryReindex s.2 τ)
      (physicalMixedCoefficientReindex C k a s τ e) =
      physicalMixedCoefficientObservablePhase C k a Φ s e :=
  physical_small_big_observable_phase_reindex _ _ B _ _ _ Φ s τ e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_coefficient_signed_memory_symmetric
    (V : G → ℝ) (baseline : ∀ g, P g → ℝ) (ρ : ℝ) (Vs : S → ℝ) (q : ℝ)
    (initial : ∀ g, Finset (P g))
    (Ψ : ∀ a (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B)),
      PhysicalMixedCoefficientEvent C k a s → ℂ)
    (hΨ : ∀ a (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B))
      (τ : ∀ g, Equiv.Perm (Fin (s.2 g).2.1.val)) (e : PhysicalMixedCoefficientEvent C k a s),
      Ψ a (s.1, productMemoryReindex s.2 τ) (physicalMixedCoefficientReindex C k a s τ e) = Ψ a s e)
    (f : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B) → ℂ)
    (hf : ∀ s, ProductMemorySymmetric (fun x => f (s,x))) :
    ∀ s, ProductMemorySymmetric (fun x =>
      physicalMixedCoefficientAction C k V baseline ρ Vs q initial Ψ f (s,x)) := by
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  intro s x g τ
  unfold physicalMixedCoefficientAction
  apply sum_congr rfl
  intro a _
  apply congrArg (fun z : ℂ => (physicalAuxMass V C a : ℂ) * z)
  have hphase : ∀ (y : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B))
      (σ : ∀ h, Equiv.Perm (Fin (y.2 h).2.1.val)) (e : PhysicalMixedCoefficientEvent C k a y),
      (if ∀ h i, ((physicalMixedCoefficientReindex C k a y σ e).2.2 h).2.2.2 i ∉ initial h then
        Ψ a (y.1, productMemoryReindex y.2 σ) (physicalMixedCoefficientReindex C k a y σ e) else 0) =
      (if ∀ h i, (e.2.2 h).2.2.2 i ∉ initial h then Ψ a y e else 0) := by
    intro y σ e
    change (if ∀ h i, (e.2.2 h).2.2.2 i ∉ initial h then
        Ψ a (y.1, productMemoryReindex y.2 σ) (physicalMixedCoefficientReindex C k a y σ e) else 0) = _
    rw [hΨ a y σ e]
  exact physical_small_big_full_signed_memory_symmetric _ _ B _ _ _ ρ V _ Vs q _ hphase f hf s x g τ
end
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_joint_average_smul
    {S G : Type*} [Fintype S] [DecidableEq S] [Fintype G] [DecidableEq G]
    {Ps : S → Finset ℕ} {P Z : G → Type*} {J ell B : ℕ} {M : G → ℕ}
    (c : ℂ) (f : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P Z M B) → ℂ) :
    physicalSmallBigJointAverage (c • f) = c • physicalSmallBigJointAverage f := by
  funext s
  simp only [physical_small_big_joint_average_eq_sum, Pi.smul_apply, smul_eq_mul, mul_sum]
  apply sum_congr rfl
  intro e _
  ring
section
variable {S G : Type} [Fintype S] [Fintype G] [DecidableEq G]
  {Ps : S → Finset ℕ} {P : G → Finset ℕ} {J ell B : ℕ}
  (C : G → Finset (Fin J)) (k : ℤ)
  (V : G → ℝ) (baseline : ∀ g, P g → ℝ) (ρ : ℝ) (Vs : S → ℝ) (q : ℝ)
  (initial : ∀ g, Finset (P g))
  (Ψ : ∀ a (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B)),
    PhysicalMixedCoefficientEvent C k a s → ℂ)
  (f : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B) → ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_coefficient_phase_mul (c : ℂ) :
    physicalMixedCoefficientAction C k V baseline ρ Vs q initial
      (fun a s e => c * Ψ a s e) f =
      c • physicalMixedCoefficientAction C k V baseline ρ Vs q initial Ψ f := by
  funext s
  simp only [physicalMixedCoefficientAction, physicalSmallBigFullPhasedAction,
    physicalSmallBigPhasedAction, Pi.smul_apply, smul_eq_mul, mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro e _
  split_ifs <;> ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_coefficient_phase_normalize (c : ℝ)
    (hΨ : ∀ a s e, ‖Ψ a s e‖ ≤ c) :
    physicalMixedCoefficientAction C k V baseline ρ Vs q initial Ψ f =
      (c : ℂ) • physicalMixedCoefficientAction C k V baseline ρ Vs q initial
        (fun a s e => Ψ a s e / (c : ℂ)) f := by
  rw [← physical_mixed_coefficient_phase_mul]
  congr 1
  funext a s e
  exact (real_bound_mul_div_eq (hΨ a s e)).symm
end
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
    (history : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P))
    (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
section Ghost
variable [∀ g p, NeZero (n g p)] (j : J) (htag : steps.get u = some (.inl j)) (sk : CoupledGhostSkeleton M B s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_ghost_skeleton_stage_sum (F : CoupledGhostSamples M B s sk → ℝ) :
    let embed := fun i => (fullMixedCommonGhostSampleEmbedding S B j steps u htag s sk) ((fullMixedCommonGhostSampleOrder S B j steps u htag s sk) i)
    let owner := fullMixedCommonIndexStage M B steps
    let values := fun births => fullMixedCommonHistoryWrite n S B A Δ D steps u s
      (fullMixedTaggedOwnerEvent n S B A Δ D steps u (some (.inl j)) htag s ((fullPermutationGhostBirthEquiv n S B A Δ D s j).symm ⟨sk, births⟩)) history
    let localValues := fun births i => (⟨(fullMixedCommonGhostSampleOrder S B j steps u htag s sk i).1, (births (fullMixedCommonGhostSampleOrder S B j steps u htag s sk i)).1⟩ : Sigma P)
    (∑ births : CoupledGhostSamples M B s sk,
      if birthForestStageCondition owner u.succ (values births) code then F births else 0) =
      if birthForestStageSupport owner u.succ (ownerSampleSupport embed owner u.succ history) code then
        ∑ births : CoupledGhostSamples M B s sk,
          if birthForestEqualValues (restrictedBirthCode embed code) (localValues births) ∧
            birthLabelsAnchored (fun i => (restrictedBirthAnchors embed code history i).join) (localValues births)
          then F births else 0
      else 0 := by
  dsimp only
  have h := owner_sample_stage_sum (fun i => (fullMixedCommonGhostSampleEmbedding S B j steps u htag s sk) ((fullMixedCommonGhostSampleOrder S B j steps u htag s sk) i))
    (full_mixed_common_ghost_sample_strictMono S B j steps u htag s sk)
    (fullMixedCommonIndexStage M B steps)
    (full_mixed_common_index_stage_monotone M B steps) u.succ
    (fun i => full_mixed_common_ghost_sample_owner S B j steps u htag s sk (fullMixedCommonGhostSampleOrder S B j steps u htag s sk i))
    code (fun births => fullMixedCommonHistoryWrite n S B A Δ D steps u s
      (fullMixedTaggedOwnerEvent n S B A Δ D steps u (some (.inl j)) htag s ((fullPermutationGhostBirthEquiv n S B A Δ D s j).symm ⟨sk, births⟩)) history)
    history (fun births i => (⟨(fullMixedCommonGhostSampleOrder S B j steps u htag s sk i).1, (births (fullMixedCommonGhostSampleOrder S B j steps u htag s sk i)).1⟩ : Sigma P))
    (by
      intro births i
      constructor
      · intro hi
        obtain ⟨c, hc⟩ := (full_mixed_common_ghost_history_sample_coverage n S B A Δ D steps u s history
          j htag sk births i).mp hi
        refine ⟨(fullMixedCommonGhostSampleOrder S B j steps u htag s sk).symm c, ?_⟩
        dsimp only
        rw [Equiv.apply_symm_apply]
        exact hc
      · rintro ⟨i, rfl⟩
        exact (full_mixed_common_ghost_history_sample_coverage n S B A Δ D steps u s history
          j htag sk births _).mpr ⟨(fullMixedCommonGhostSampleOrder S B j steps u htag s sk) i, rfl⟩)
    (fun births i hi => full_mixed_common_history_write_other n S B A Δ D steps u s _ history i (full_mixed_common_history_owner_ne M B steps u i hi))
    (fun births i => full_mixed_common_ghost_history_sample_label n S B A Δ D steps u s history
      j htag sk births (fullMixedCommonGhostSampleOrder S B j steps u htag s sk i)) F
  convert h using 1
  split_ifs
  · apply sum_congr rfl
    intro z _
    split_ifs <;> rfl
  · rfl
end Ghost
section Edge
variable (k : K) (htag : steps.get u = some (.inr k)) (sk : FullActiveEdgeSkeleton n (S k) B (A k) (Δ k) (D k) s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_edge_skeleton_stage_sum (F : FullActiveEdgeSamples n (S k) B (A k) (Δ k) (D k) s sk → ℝ) :
    let embed := fun i => (fullMixedCommonEdgeSampleEmbedding n S B k steps u htag (A k) (Δ k) (D k) s sk) ((fullMixedCommonEdgeSampleOrder n S B k steps u htag (A k) (Δ k) (D k) s sk) i)
    let owner := fullMixedCommonIndexStage M B steps
    let values := fun fresh => fullMixedCommonHistoryWrite n S B A Δ D steps u s
      (fullMixedTaggedOwnerEvent n S B A Δ D steps u (some (.inr k)) htag s ((fullPermutationEdgeBirthEquiv n S B A Δ D s k).symm ⟨sk, fresh⟩)) history
    let localValues := fun fresh i => (⟨(fullMixedCommonEdgeSampleOrder n S B k steps u htag (A k) (Δ k) (D k) s sk i).1, fresh (fullMixedCommonEdgeSampleOrder n S B k steps u htag (A k) (Δ k) (D k) s sk i)⟩ : Sigma P)
    (∑ fresh : FullActiveEdgeSamples n (S k) B (A k) (Δ k) (D k) s sk,
      if birthForestStageCondition owner u.succ (values fresh) code then F fresh else 0) =
      if birthForestStageSupport owner u.succ (ownerSampleSupport embed owner u.succ history) code then
        ∑ fresh : FullActiveEdgeSamples n (S k) B (A k) (Δ k) (D k) s sk,
          if birthForestEqualValues (restrictedBirthCode embed code) (localValues fresh) ∧
            birthLabelsAnchored (fun i => (restrictedBirthAnchors embed code history i).join) (localValues fresh)
          then F fresh else 0
      else 0 := by
  dsimp only
  have h := owner_sample_stage_sum (fun i => (fullMixedCommonEdgeSampleEmbedding n S B k steps u htag (A k) (Δ k) (D k) s sk) ((fullMixedCommonEdgeSampleOrder n S B k steps u htag (A k) (Δ k) (D k) s sk) i))
    (full_mixed_common_edge_sample_strictMono n S B k steps u htag (A k) (Δ k) (D k) s sk)
    (fullMixedCommonIndexStage M B steps)
    (full_mixed_common_index_stage_monotone M B steps) u.succ
    (fun i => full_mixed_common_edge_sample_owner n S B k steps u htag (A k) (Δ k) (D k) s sk (fullMixedCommonEdgeSampleOrder n S B k steps u htag (A k) (Δ k) (D k) s sk i))
    code (fun fresh => fullMixedCommonHistoryWrite n S B A Δ D steps u s
      (fullMixedTaggedOwnerEvent n S B A Δ D steps u (some (.inr k)) htag s ((fullPermutationEdgeBirthEquiv n S B A Δ D s k).symm ⟨sk, fresh⟩)) history)
    history (fun fresh i => (⟨(fullMixedCommonEdgeSampleOrder n S B k steps u htag (A k) (Δ k) (D k) s sk i).1, fresh (fullMixedCommonEdgeSampleOrder n S B k steps u htag (A k) (Δ k) (D k) s sk i)⟩ : Sigma P))
    (by
      intro fresh i
      constructor
      · intro hi
        obtain ⟨c, hc⟩ := (full_mixed_common_edge_history_sample_coverage n S B A Δ D steps u s history
          k htag sk fresh i).mp hi
        refine ⟨(fullMixedCommonEdgeSampleOrder n S B k steps u htag (A k) (Δ k) (D k) s sk).symm c, ?_⟩
        dsimp only
        rw [Equiv.apply_symm_apply]
        exact hc
      · rintro ⟨i, rfl⟩
        exact (full_mixed_common_edge_history_sample_coverage n S B A Δ D steps u s history
          k htag sk fresh _).mpr ⟨(fullMixedCommonEdgeSampleOrder n S B k steps u htag (A k) (Δ k) (D k) s sk) i, rfl⟩)
    (fun fresh i hi => full_mixed_common_history_write_other n S B A Δ D steps u s _ history i (full_mixed_common_history_owner_ne M B steps u i hi))
    (fun fresh i => full_mixed_common_edge_history_sample_label n S B A Δ D steps u s history
      k htag sk fresh (fullMixedCommonEdgeSampleOrder n S B k steps u htag (A k) (Δ k) (D k) s sk i)) F
  convert h using 1
  split_ifs
  · apply sum_congr rfl
    intro z _
    split_ifs <;> rfl
  · rfl
end Edge
end Full
end Bounty
end
section
open Finset Classical
namespace Bounty
section Reindex
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} [∀ g, Fintype (P g)]
    {M : Fin N → ℕ}
    (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
    (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*) [∀ k c, Fintype (A k c)]
    (Δ D : ∀ k c, A k c → Fin N → ℤ)
    (ω : ∀ k c, A k c → ℝ) (μ : ∀ g, P g → ℝ) (q : J → ℝ) (ρ v : ℝ) (V : Fin N → ℝ)
    (steps : List (Option (J ⊕ K))) (u : Fin steps.length)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (history : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P))
    (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_ghost_stage_reindex (j : J) (htag : steps.get u = some (.inl j)) :
    let _ : ∀ (tag : Option (J ⊕ K)) s, Fintype (FullPermutationMixedEvent n S B A Δ D tag s) :=
      fullPermutationMixedEventFintype n S B A Δ D
    (∑ e : FullPermutationMixedEvent n S B A Δ D (some (.inl j)) s,
      |fullPermutationMixedEventWeight n S B A Δ D ω μ q ρ V (some (.inl j)) s e| *
        fullMixedCommonForestHistoryGain n S B A Δ D steps code u.val (some (.inl j)) s e history *
        productLengthLyapunov v (fullPermutationMixedEventTarget n S B A Δ D (some (.inl j)) s e)) =
    ∑ sk : CoupledGhostSkeleton M B s, ∑ z : CoupledGhostSamples M B s sk,
      if birthForestStageCondition
        (fullMixedCommonIndexStage M B steps) u.succ
        (fullMixedCommonHistoryWrite n S B A Δ D steps u s
          (fullMixedTaggedOwnerEvent n S B A Δ D steps u (some (.inl j)) htag s ((fullPermutationGhostBirthEquiv n S B A Δ D s j).symm ⟨sk, z⟩)) history) code then
        |coupledGhostJointEventWeight
          (fun g => physicalGhostRetention (n g) (q j) ρ)
          (fun g => physicalGhostTermination (n g) (q j) ρ)
          (fun g => physicalGhostBirth (n g) (q j) ρ (V g))
          (fun g => unrestrictedResidueWeight (μ g)) M B s
          ((coupledGhostSkeletonEquiv M B s).symm ⟨sk, z⟩)| * productLengthLyapunov v (coupledGhostJointEventTarget M B s ((coupledGhostSkeletonEquiv M B s).symm ⟨sk, z⟩))
      else 0 := by
  let _ : ∀ (tag : Option (J ⊕ K)) s, Fintype (FullPermutationMixedEvent n S B A Δ D tag s) :=
      fullPermutationMixedEventFintype n S B A Δ D
  have he := ((fullPermutationGhostBirthEquiv n S B A Δ D s j).symm.sum_comp (fun e =>
    |fullPermutationMixedEventWeight n S B A Δ D ω μ q ρ V (some (.inl j)) s e| *
      fullMixedCommonForestHistoryGain n S B A Δ D steps code u.val (some (.inl j)) s e history *
      productLengthLyapunov v (fullPermutationMixedEventTarget n S B A Δ D (some (.inl j)) s e))).symm
  rw [Fintype.sum_sigma] at he
  refine he.trans ?_
  apply sum_congr rfl
  intro sk _
  apply sum_congr rfl
  intro z _
  rw [full_mixed_common_forest_history_gain_tagged n S B A Δ D steps code u (some (.inl j)) htag,
    full_permutation_ghost_skeleton_weight, full_permutation_ghost_skeleton_target]
  split_ifs <;> simp only [mul_one, mul_zero, zero_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_edge_stage_reindex (k : K) (htag : steps.get u = some (.inr k)) :
    let _ : ∀ (tag : Option (J ⊕ K)) s, Fintype (FullPermutationMixedEvent n S B A Δ D tag s) :=
      fullPermutationMixedEventFintype n S B A Δ D
    (∑ e : FullPermutationMixedEvent n S B A Δ D (some (.inr k)) s,
      |fullPermutationMixedEventWeight n S B A Δ D ω μ q ρ V (some (.inr k)) s e| *
        fullMixedCommonForestHistoryGain n S B A Δ D steps code u.val (some (.inr k)) s e history *
        productLengthLyapunov v (fullPermutationMixedEventTarget n S B A Δ D (some (.inr k)) s e)) =
    ∑ sk : FullActiveEdgeSkeleton n (S k) B (A k) (Δ k) (D k) s, ∑ z : FullActiveEdgeSamples n (S k) B (A k) (Δ k) (D k) s sk,
      if birthForestStageCondition
        (fullMixedCommonIndexStage M B steps) u.succ
        (fullMixedCommonHistoryWrite n S B A Δ D steps u s
          (fullMixedTaggedOwnerEvent n S B A Δ D steps u (some (.inr k)) htag s ((fullPermutationEdgeBirthEquiv n S B A Δ D s k).symm ⟨sk, z⟩)) history) code then
        |fullActiveEdgeEventWeight n (S k) B (A k) (Δ k) (D k) (ω k) μ ρ V s ((fullActiveEdgeSkeletonEquiv n (S k) B (A k) (Δ k) (D k) s).symm ⟨sk, z⟩)| * productLengthLyapunov v (fullActiveEdgeEventTarget n (S k) B (A k) (Δ k) (D k) s ((fullActiveEdgeSkeletonEquiv n (S k) B (A k) (Δ k) (D k) s).symm ⟨sk, z⟩))
      else 0 := by
  let _ : ∀ (tag : Option (J ⊕ K)) s, Fintype (FullPermutationMixedEvent n S B A Δ D tag s) :=
      fullPermutationMixedEventFintype n S B A Δ D
  have he := ((fullPermutationEdgeBirthEquiv n S B A Δ D s k).symm.sum_comp (fun e =>
    |fullPermutationMixedEventWeight n S B A Δ D ω μ q ρ V (some (.inr k)) s e| *
      fullMixedCommonForestHistoryGain n S B A Δ D steps code u.val (some (.inr k)) s e history *
      productLengthLyapunov v (fullPermutationMixedEventTarget n S B A Δ D (some (.inr k)) s e))).symm
  rw [Fintype.sum_sigma] at he
  refine he.trans ?_
  apply sum_congr rfl
  intro sk _
  apply sum_congr rfl
  intro z _
  rw [full_mixed_common_forest_history_gain_tagged n S B A Δ D steps code u (some (.inr k)) htag,
    full_permutation_edge_skeleton_weight, full_permutation_edge_skeleton_target]
  split_ifs <;> simp only [mul_one, mul_zero, zero_mul]
end Reindex
end Bounty
end
section
open Finset Classical
namespace Bounty
section Factor
variable {J K : Type*} {N : ℕ} (M : Fin N → ℕ) (B : ℕ) (steps : List (Option (J ⊕ K)))
    (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedCommonSelectedAt (t : ℕ) : ℕ :=
  if ht : t < steps.length then ∑ g, fullMixedCommonSelectedCount M B steps code ⟨t, ht⟩ g else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_selected_at_owner (u : Fin steps.length) :
    fullMixedCommonSelectedAt M B steps code u.val = ∑ g, fullMixedCommonSelectedCount M B steps code u g := by
  unfold fullMixedCommonSelectedAt
  rw [dif_pos u.isLt]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_selected_at_sum
    (hcode : ∀ i, fullMixedCommonIndexStage M B steps i = 0 → code i = none) :
    (∑ u : Fin steps.length, fullMixedCommonSelectedAt M B steps code u.val) = birthForestRank code := by
  simp only [full_mixed_common_selected_at_owner]
  exact full_mixed_common_selected_count_sum M B steps code hcode
variable {P : Fin N → Type*} [∀ g, Fintype (P g)]
    (μ : ∀ g, P g → ℝ) (q : J → ℝ) (ρ v vmin : ℝ) (V : Fin N → ℝ) (T : ℕ) (β : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedCommonForestRowFactor (t : ℕ) (tag : Option (J ⊕ K)) : ℝ :=
  β ^ fullMixedCommonSelectedAt M B steps code t * fullMixedLengthRowFactor μ q ρ v vmin V T tag
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_forest_row_factor_nonneg
    (hβ : 0 ≤ β) (hρ : ρ < 1) (hv : 0 ≤ v) (t : ℕ) (tag : Option (J ⊕ K)) :
    0 ≤ fullMixedCommonForestRowFactor M B steps code μ q ρ v vmin V T β t tag :=
  mul_nonneg (pow_nonneg hβ _)
    (fullMixedLengthRowFactor_nonneg μ q ρ v vmin V T hρ hv tag)
end Factor
end Bounty
end
section
open Finset Filter
namespace Bounty
end Bounty
end
section
open Finset Classical
namespace Bounty
section Envelope
variable {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
  (P : G → Finset ℕ) (V : G → ℝ) (probes : G → Finset (Fin J))
  (r t : Finset G) (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ) (hξ : 0 < ξ)
include hξ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_unshared_prime_three_phase_norm_le
    (i : RepeatedBigPrimePatternIndex (ell := ell) probes r t)
    (u v : GroupMarkedLists P (fun g => ell + (repeatedBigPrimePatternCut probes r t i g).card))
    (aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t i))
    (a b c : ℝ) (w z d : ℕ) :
    let kept := fun U : Finset (RepeatedBigFlatIndex G J ell) =>
      primeProductRetainedCells (fun j : U => P j.val.1) (fun j => V j.val.1) h ξ
    ‖(repeatedBigPrimePatternWeight probes r t i *
      physicalUnsharedPrimePatternKernel P V probes r t hrt Q h kept i u v aux) *
        physicalPhase a w * physicalPhase b z * physicalPhase c d‖ ≤
      repeatedBigPrimePatternBound probes r t Q ξ i := by
  intro kept
  simpa only [norm_mul, physical_phase_norm, mul_one] using
    physical_unshared_weighted_prime_pattern_norm_le P V probes r t hrt Q h ξ hξ i u v aux
end Envelope
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_bad_original_pair_norm_le {G : Type*} [Fintype G] [dG : DecidableEq G]
    (P : G → Finset ℕ) {J ell : ℕ} (C : G → Finset (Fin J))
    (hprime : ∀ g p, p ∈ P g → p.Prime)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (V : G → ℝ) (hV : ∀ g, 0 < V g)
    (hMass : ∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (aux : PhysicalAuxLabels P C) {w z : ℕ} (hw : 0 < w) (hz : 0 < z)
    {Pmin : ℝ} (hPmin : 0 < Pmin) (hp : ∀ g (p : P g), Pmin ≤ (p.val : ℝ))
    (K : PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → ℂ)
    {H : ℝ} (hH : 0 ≤ H) (hK : ∀ L R, physicalSharedCompatible C L R → ‖K L R‖ ≤ H) :
    ‖∑ L : PhysicalMarkLists P J ell, ∑ R : PhysicalMarkLists P J ell,
      if physicalSharedCompatible C L R then
        ((physicalStateMass V J ell * physicalCompletionMass V C ell /
          (physicalSharedFactor C L : ℝ) : ℝ) : ℂ) *
        (if ¬(∀ g j, physicalSharedAux C L g j ∉ physicalSharedForbidden C aux g w z) then
          ((physicalVertexWeight L q ((physicalSharedFactor C L : ℤ) * (w : ℤ)) *
            physicalVertexWeight R q ((physicalSharedFactor C L : ℤ) * (z : ℤ)) : ℝ) : ℂ) * K L R
        else 0)
      else 0‖ ≤
      (markedDivisorWeight univ P q V (fun g => ell + (C g).card) (w : ℤ) *
        markedDivisorWeight univ P q V (fun g => ell + (C g).card) (z : ℤ)) *
      ((∑ g, (J - (C g).card : ℕ) *
          (Real.log w / Real.log 2 + Real.log z / Real.log 2 + J) / (V g * Pmin)) *
        (H / q ^ (2 * ∑ g : G, (J - (C g).card)))) := by
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  let B : ℝ := H / q ^ (2 * ∑ g : G, (J - (C g).card))
  let δ : ℝ := ∑ g, (J - (C g).card : ℕ) *
    (Real.log w / Real.log 2 + Real.log z / Real.log 2 + J) / (V g * Pmin)
  let β : GroupMarkedLists P (fun g => ell + (C g).card) →
      GroupMarkedLists P (fun g => ell + (C g).card) →
      PhysicalAuxLabels P (fun g => univ \ C g) → ℂ :=
    fun _ _ s => if ¬(∀ g j, s g j ∉ physicalSharedForbidden C aux g w z) then (B : ℂ) else 0
  let M : ℂ := groupMarkedAverage P (fun g => ell + (C g).card) (w : ℤ) (fun u =>
    groupMarkedAverage P (fun g => ell + (C g).card) (z : ℤ) (fun v =>
      ∑ s : PhysicalAuxLabels P (fun g => univ \ C g),
        if physicalRawCutGood C u v s then
          (physicalAuxMass V (fun g => univ \ C g) s : ℂ) * β u v s else 0))
  have hB0 : 0 ≤ B := div_nonneg hH (pow_nonneg hq0.le _)
  have hδ0 : 0 ≤ δ := physical_shared_error_factor_nonneg C V (fun g => (hV g).le) hw hz hPmin.le
  have hM : ‖M‖ ≤ δ * B := by
    apply group_marked_pair_average_norm_le P (fun g => ell + (C g).card) (w : ℤ) (z : ℤ)
      _ (mul_nonneg hδ0 hB0)
    intro u v
    have hh := physical_bad_cut_mean_norm_le V C hV hMass u.val v.val aux hw hz hPmin hp
      (fun _ => (B : ℂ)) hB0 (fun _ _ => by
        simp only [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hB0, le_refl])
    convert hh using 1
    congr 1
    apply sum_congr rfl
    intro s _
    by_cases hc : physicalRawCutGood C u.val v.val s
    · by_cases ha : ∀ g j, s g j ∉ physicalSharedForbidden C aux g w z
      · have hn : ¬(physicalRawCutGood C u.val v.val s ∧
            ¬(∀ g j, s g j ∉ physicalSharedForbidden C aux g w z)) := fun h => h.2 ha
        simp only [β, if_pos hc, if_neg (not_not.mpr ha), if_neg hn, mul_zero]
      · simp only [β, if_pos hc, if_pos ha, if_pos (And.intro hc ha)]
    · have hn : ¬(physicalRawCutGood C u.val v.val s ∧
          ¬(∀ g j, s g j ∉ physicalSharedForbidden C aux g w z)) := fun h => hc h.1
      simp only [if_neg hc, if_neg hn]
  have he : (∑ L : PhysicalMarkLists P J ell, ∑ R : PhysicalMarkLists P J ell,
      if physicalSharedCompatible C L R then
        ((physicalStateMass V J ell * physicalCompletionMass V C ell /
          (physicalSharedFactor C L : ℝ) : ℝ) : ℂ) *
        ((physicalUnsharedVertex C L q (w : ℤ) * physicalUnsharedVertex C R q (z : ℤ)) *
          B * (if ¬(∀ g j, physicalSharedAux C L g j ∉ physicalSharedForbidden C aux g w z)
            then 1 else 0) : ℝ) else 0) =
      (markedDivisorWeight univ P q V (fun g => ell + (C g).card) (w : ℤ) : ℂ) *
      (markedDivisorWeight univ P q V (fun g => ell + (C g).card) (z : ℤ) : ℂ) * M := by
    convert physical_stripped_pair_sum_eq_marked_averages P C V q (w : ℤ) (z : ℤ) β using 1
    apply sum_congr rfl
    intro L _
    apply sum_congr rfl
    intro R _
    by_cases hc : physicalSharedCompatible C L R
    · simp only [if_pos hc]
      by_cases ha : ∀ g j, physicalSharedAux C L g j ∉ physicalSharedForbidden C aux g w z
      · simp only [β, if_neg (not_not.mpr ha), mul_zero, Complex.ofReal_zero]
      · simp only [β, if_pos ha, mul_one, Complex.ofReal_mul]
    · simp only [if_neg hc]
  have hWw := marked_divisor_weight_nonneg univ P hq0.le V (fun g => ell + (C g).card)
    (fun g _ => (hV g).le) (w : ℤ)
  have hWz := marked_divisor_weight_nonneg univ P hq0.le V (fun g => ell + (C g).card)
    (fun g _ => (hV g).le) (z : ℤ)
  refine (physical_pair_sum_norm_le_from_bound P C V hV
    (fun L R => if ¬(∀ g j, physicalSharedAux C L g j ∉ physicalSharedForbidden C aux g w z) then
      ((physicalVertexWeight L q ((physicalSharedFactor C L : ℤ) * (w : ℤ)) *
        physicalVertexWeight R q ((physicalSharedFactor C L : ℤ) * (z : ℤ)) : ℝ) : ℂ) * K L R else 0)
    (fun L R => (physicalUnsharedVertex C L q (w : ℤ) * physicalUnsharedVertex C R q (z : ℤ)) *
      B * (if ¬(∀ g j, physicalSharedAux C L g j ∉ physicalSharedForbidden C aux g w z) then 1 else 0))
    (fun L R hLR => physical_bad_vertex_coefficient_norm_le C L R hLR hprime hdis hq0 hq1
      (w : ℤ) (z : ℤ)
      (¬(∀ g j, physicalSharedAux C L g j ∉ physicalSharedForbidden C aux g w z))
      (K L R) (hK L R hLR))).trans ?_
  rw [he, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hWw, abs_of_nonneg hWz]
  exact mul_le_mul_of_nonneg_left hM (mul_nonneg hWw hWz)
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_good_pair_comparison {G : Type*} [Fintype G] [dG : DecidableEq G]
    (P : G → Finset ℕ) {J ell : ℕ} (C : G → Finset (Fin J))
    (hprime : ∀ g p, p ∈ P g → p.Prime)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (V : G → ℝ) (hV : ∀ g, 0 < V g)
    (hMass : ∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g)
    {q : ℝ} (hq : 0 ≤ q) (aux : PhysicalAuxLabels P C)
    {w z : ℕ} (hw : 0 < w) (hz : 0 < z)
    {Pmin : ℝ} (hPmin : 0 < Pmin) (hp : ∀ g (p : P g), Pmin ≤ (p.val : ℝ))
    (b : GroupMarkedLists P (fun g => ell + (C g).card) →
      GroupMarkedLists P (fun g => ell + (C g).card) → ℂ)
    {H : ℝ} (hH : 0 ≤ H)
    (hb : ∀ (u : GroupMarkedListsAt P (fun g => ell + (C g).card) (w : ℤ))
      (v : GroupMarkedListsAt P (fun g => ell + (C g).card) (z : ℤ)), ‖b u.val v.val‖ ≤ H) :
    ‖physicalFullPairCorrelation P C V q w z
        (fun L R => if ∀ g j, physicalSharedAux C L g j ∉ physicalSharedForbidden C aux g w z then
          b (physicalGroupUnsharedEmbedding C L) (physicalGroupUnsharedEmbedding C R) else 0) -
      (markedDivisorWeight univ P q V (fun g => ell + (C g).card) (w : ℤ) : ℂ) *
      (markedDivisorWeight univ P q V (fun g => ell + (C g).card) (z : ℤ) : ℂ) *
      groupMarkedAverage P (fun g => ell + (C g).card) (w : ℤ) (fun u =>
        groupMarkedAverage P (fun g => ell + (C g).card) (z : ℤ) (b u))‖ ≤
      (markedDivisorWeight univ P q V (fun g => ell + (C g).card) (w : ℤ) *
        markedDivisorWeight univ P q V (fun g => ell + (C g).card) (z : ℤ)) *
      ((∑ g, (J - (C g).card : ℕ) *
        (Real.log w / Real.log 2 + Real.log z / Real.log 2 + J) / (V g * Pmin)) * H) := by
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  have he := physical_good_original_pair_sum_eq_marked_averages P C hprime hdis V q aux hw hz b
  have hh := physical_cut_shared_pair_average_error C hprime V hV hMass aux hw hz hPmin hp b hH hb
  have hWw := marked_divisor_weight_nonneg univ P hq V (fun g => ell + (C g).card)
    (fun g _ => (hV g).le) (w : ℤ)
  have hWz := marked_divisor_weight_nonneg univ P hq V (fun g => ell + (C g).card)
    (fun g _ => (hV g).le) (z : ℤ)
  unfold physicalFullPairCorrelation
  simp only [mul_ite, mul_zero] at he ⊢
  rw [he, ← mul_sub, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
    Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hWw, abs_of_nonneg hWz]
  exact mul_le_mul_of_nonneg_left hh (mul_nonneg hWw hWz)
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_auxiliary_error_average {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J : ℕ} (V : G → ℝ) (C : G → Finset (Fin J))
    (hV : ∀ g, 0 < V g) (hMass : ∀ g, ∑ p ∈ P g, 1/(p : ℝ) = V g)
    (F : PhysicalAuxLabels P C → ℂ) {B : ℝ} (hF : ∀ aux, ‖F aux‖ ≤ B) :
    ‖∑ aux : PhysicalAuxLabels P C, (physicalAuxMass V C aux : ℂ) * F aux‖ ≤ B := by
  calc
    _ ≤ ∑ aux : PhysicalAuxLabels P C, ‖(physicalAuxMass V C aux : ℂ) * F aux‖ := norm_sum_le _ _
    _ ≤ ∑ aux : PhysicalAuxLabels P C, physicalAuxMass V C aux * B := by
      apply sum_le_sum
      intro aux _
      have hm := physical_aux_mass_nonneg V C (fun g => (hV g).le) aux
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hm]
      exact mul_le_mul_of_nonneg_left (hF aux) hm
    _ = B := by rw [← sum_mul, physical_aux_mass_sum V C hV hMass, one_mul]
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_fixed_root_full_pair_guarded
    {G : Type*} [Fintype G] [DecidableEq G] {P : G → Finset ℕ} {J ell : ℕ}
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (hprime : ∀ g p, p ∈ P g → p.Prime)
    (V : G → ℝ) (C : G → Finset (Fin J)) (q a b : ℝ) (k : ℤ)
    (K : PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P C → ℂ)
    (aux : PhysicalAuxLabels P C) (positions W : Finset ℤ)
    (hW : ∀ L : PhysicalMarkLists P J ell, ∀ n ∈ positions,
      n / physicalSharedFactor C L ∈ W)
    (f g : ℤ → ℂ) (Ψ : ℝ → ℂ) (Z : ℝ)
    (hf : ∀ (L : PhysicalMarkLists P J ell) w,
      f ((physicalSharedFactor C L : ℤ) * w) = f w)
    (hg : ∀ (L : PhysicalMarkLists P J ell) w,
      g ((physicalSharedFactor C L : ℤ) * w) = g w) :
    physicalFixedRootCorrelation V C q (-(a+b)) k K aux positions
      (fun n => physicalPhase (-a) n.natAbs * f n)
      (fun n => physicalPhase b n.natAbs * g n) Ψ Z =
    (physicalAuxMass V C aux : ℂ) * ∑ w ∈ W,
      (Ψ ((w : ℝ) / (Z * physicalFreeFactor C aux)) * (w : ℂ)⁻¹ *
        (starRingEnd ℂ) (f w) * g (w + k * (physicalFreeFactor C aux : ℕ))) *
      physicalFullPairCorrelation P C V q w.natAbs
        (w + k * (physicalFreeFactor C aux : ℕ)).natAbs (fun L R =>
          if (physicalSharedFactor C L : ℤ) * w ∈ positions ∧
              (physicalSharedFactor C L : ℤ) *
                (w + k * (physicalFreeFactor C aux : ℕ)) ∈ positions then
            physicalPhasedPairCoefficient C K aux a b w.natAbs
              (w + k * (physicalFreeFactor C aux : ℕ)).natAbs L R
          else 0) := by
  rw [physical_fixed_root_reindex_guarded hdis hprime V C q (-(a+b)) k K aux positions W hW]
  conv_lhs =>
    arg 2
    arg 2
    ext L
    rw [sum_comm]
  conv_lhs => arg 2; rw [sum_comm]
  rw [mul_sum, mul_sum]
  apply sum_congr rfl
  intro w _
  simpa only [mul_assoc] using
    physical_scaled_root_sum_full_pair hprime V C q a b k K aux positions w f g Ψ Z hf hg
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalFreePrimeSet {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J : ℕ} (C : G → Finset (Fin J)) (aux : PhysicalAuxLabels P C) : Finset ℕ :=
  univ.biUnion (fun g => univ.image (fun j : C g => (aux g j).val))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mem_free_prime_set {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J : ℕ} (C : G → Finset (Fin J)) (aux : PhysicalAuxLabels P C) (p : ℕ) :
    p ∈ physicalFreePrimeSet C aux ↔ ∃ g j, (aux g j).val = p := by
  simp only [physicalFreePrimeSet, mem_biUnion, mem_univ, true_and, mem_image]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_free_prime_set_card {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J : ℕ} (C : G → Finset (Fin J)) (aux : PhysicalAuxLabels P C) :
    (physicalFreePrimeSet C aux).card ≤ ∑ g : G, (C g).card := by
  apply card_biUnion_le.trans
  apply sum_le_sum
  intro g _
  exact card_image_le.trans_eq (by simp)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_free_label_dvd_factor {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J : ℕ} (C : G → Finset (Fin J)) (aux : PhysicalAuxLabels P C)
    (g : G) (j : C g) : (aux g j).val ∣ physicalFreeFactor C aux := by
  apply dvd_trans (dvd_prod_of_mem (fun j : C g => (aux g j).val) (mem_univ j))
  exact dvd_prod_of_mem (fun g => ∏ j : C g, (aux g j).val) (mem_univ g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_free_prime_set_dvd_step {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J : ℕ} (C : G → Finset (Fin J)) (aux : PhysicalAuxLabels P C)
    (k : ℤ) {p : ℕ} (hp : p ∈ physicalFreePrimeSet C aux) :
    (p : ℤ) ∣ k * (physicalFreeFactor C aux : ℕ) := by
  obtain ⟨g, j, rfl⟩ := (physical_mem_free_prime_set C aux p).mp hp
  apply dvd_mul_of_dvd_right
  exact_mod_cast physical_free_label_dvd_factor C aux g j
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_long_rough_harmonic_power_bound_radius {a CRadius : ℝ}
    (ha : 0 < a) (hRadius : 0 < CRadius) (T Bsave : ℝ) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ᶠ L : ℝ in atTop,
      ∀ Y : ℝ, Real.exp (a*L) ≤ Y →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q : ℝ) ≤ L^T →
      ∀ u : ℝ, L^B0 ≤ |u| → |u| ≤ (Real.exp (CRadius*L))^2 →
      ∀ m n : ℕ, m ≤ n → Y ≤ (m : ℝ)+1 → (n : ℝ) ≤ 2*Y →
        ‖∑ i ∈ (Ioc m n).filter (fun i : ℕ =>
          ∀ p ∈ i.primeFactors, Real.exp (Real.sqrt L) < (p : ℝ)),
            harmonicMellinWeight u i*χ (i : ZMod q)‖ ≤ L^(-Bsave) := by
  obtain ⟨δ,C,K,N0,hδ,hC,hK,hN0,hraw⟩ := exists_rough_harmonic_phase_bound (a/CRadius) (div_pos ha hRadius)
  refine ⟨max 1 (Bsave+2),lt_of_lt_of_le zero_lt_one (le_max_left _ _),?_⟩
  have hfirst := eventually_exp_neg_rpow_mul_rpow_le
    (by norm_num : (0 : ℝ) < 1/8) (by norm_num : (0 : ℝ) < 1) 0 (Bsave+1)
  have hsecond := eventually_exp_neg_rpow_mul_rpow_le
    (by norm_num : (0 : ℝ) < 1) (half_pos ha) 0 (Bsave+1)
  have hthird := eventually_exp_neg_rpow_mul_rpow_le
    (by norm_num : (0 : ℝ) < 1) (show 0 < a*δ/2 by positivity) 1 (Bsave+1)
  filter_upwards [eventually_rough_cell_sieve_parameters ha,
    eventually_long_rough_sieve_scales ha T N0,hfirst,hsecond,hthird,
    eventually_ge_atTop (3*K*(3+4*C)),eventually_ge_atTop (1 : ℝ)]
    with L hpar hscale he1 he2 he3 hconstant hL
  intro Y hY q hqInst χ hqT u hu huX m n hmn hYm hnY
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hq : 0 < (q : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne q)
  obtain ⟨hthreshold,hN,hlevel,hlog⟩ := hscale Y (q : ℝ) hY hq hqT
  have hu0 : 0 < |u| := (Real.rpow_pos_of_pos hL0 _).trans_le hu
  have hune : u ≠ 0 := abs_pos.mp hu0
  have hx : 1 ≤ Real.exp (CRadius*L) := Real.one_le_exp (mul_nonneg hRadius.le hL0.le)
  have hscaleEq : (Real.exp (CRadius*L))^(a/CRadius/2) = (Real.exp L)^(a/2) := by
    rw [← Real.exp_mul, ← Real.exp_mul]
    congr 1
    field_simp
  have hscaled := hscaleEq.le.trans hN
  have hb := hraw (Real.exp (Real.sqrt L)) (roughCellSieveOrder L)
    hpar.2.2.1 hpar.1 hpar.2.1 Y (Real.exp (CRadius*L)) u m n q χ hmn hYm hnY
    hthreshold hx hscaled hune huX
  let Z : ℝ := (Real.exp (Real.sqrt L))^(4*(roughCellSieveOrder L : ℝ)+2)
  let N : ℝ := Y/(Z*(q : ℝ))
  have hN' : Real.exp ((a/2)*L) ≤ N := by
    simpa only [N,Z,← Real.exp_mul,mul_comm L] using hN
  have hNpos : 0 < N := (Real.exp_pos _).trans_le hN'
  have hNpow : N^(-δ) ≤ Real.exp (-(a*δ/2)*L) := by
    have hp := Real.rpow_le_rpow_of_nonpos (Real.exp_pos _) hN' (neg_nonpos.mpr hδ.le)
    apply hp.trans_eq
    rw [← Real.exp_mul]
    congr 1
    ring
  simp only [neg_one_mul,Real.rpow_zero,mul_one] at he1
  simp only [Real.rpow_one,Real.rpow_zero,mul_one] at he2
  simp only [Real.rpow_one] at he3
  have huLower : L^(Bsave+2) ≤ |u| :=
    (Real.rpow_le_rpow_of_exponent_le hL (le_max_right _ _)).trans hu
  have huInv : 1/|u| ≤ L^(-(Bsave+2)) := by
    have hi := one_div_le_one_div_of_le (Real.rpow_pos_of_pos hL0 _) huLower
    simpa only [one_div,Real.rpow_neg hL0.le] using hi
  have hp1 : L*(1/|u|) ≤ L^(-(Bsave+1)) := by
    apply (mul_le_mul_of_nonneg_left huInv hL0.le).trans_eq
    nth_rw 1 [← Real.rpow_one L]
    rw [← Real.rpow_add hL0]
    congr 1
    ring
  have hp2 : L*N^(-δ) ≤ L^(-(Bsave+1)) :=
    (mul_le_mul_of_nonneg_left hNpow hL0.le).trans (by simpa only [mul_comm] using he3)
  have hosc : C*Real.log (2*Real.exp (Real.sqrt L))*(1/|u|+N^(-δ)) ≤
      (4*C)*L^(-(Bsave+1)) := by
    calc
      _ ≤ C*(2*L)*(1/|u|+N^(-δ)) := by
        apply mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog hC.le)
        positivity
      _ = (2*C)*(L*(1/|u|)+L*N^(-δ)) := by ring
      _ ≤ (2*C)*(L^(-(Bsave+1))+L^(-(Bsave+1))) :=
        mul_le_mul_of_nonneg_left (add_le_add hp1 hp2) (by positivity)
      _ = _ := by ring
  have heOrder : Real.exp (-(roughCellSieveOrder L : ℝ)) ≤ L^(-(Bsave+1)) :=
    hpar.2.2.2.2.trans he1
  have heLevel : Z/Y ≤ L^(-(Bsave+1)) := hlevel.trans he2
  calc
    _ ≤ 3*K*(2*Real.exp (-(roughCellSieveOrder L : ℝ))+Z/Y+
        C*Real.log (2*Real.exp (Real.sqrt L))*(1/|u|+N^(-δ))) := hb
    _ ≤ 3*K*((3+4*C)*L^(-(Bsave+1))) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      nlinarith
    _ = (3*K*(3+4*C))*L^(-(Bsave+1)) := by ring
    _ ≤ L*L^(-(Bsave+1)) := mul_le_mul_of_nonneg_right hconstant (by positivity)
    _ = L^(-Bsave) := by
      nth_rw 1 [← Real.rpow_one L]
      rw [← Real.rpow_add hL0]
      congr 1
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_long_roughBand_harmonic_power_bound_radius {a CRadius : ℝ}
    (ha : 0 < a) (hRadius : 0 < CRadius) (T Bsave : ℝ) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ᶠ L : ℝ in atTop,
      ∀ Y : ℝ, Real.exp (a*L) ≤ Y →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q : ℝ) ≤ L^T →
      ∀ u : ℝ, L^B0 ≤ |u| → |u| ≤ (Real.exp (CRadius*L))^2 →
      ∀ A B : ℝ, Y ≤ A → A ≤ B → B ≤ 2*Y →
        ‖∑ i ∈ roughBand A B (Real.exp (Real.sqrt L)),
            harmonicMellinWeight u i*χ (i : ZMod q)‖ ≤ L^(-Bsave) := by
  obtain ⟨B0,hB0,hbound⟩ := eventually_long_rough_harmonic_power_bound_radius ha hRadius T Bsave
  refine ⟨B0,hB0,?_⟩
  filter_upwards [hbound] with L hL
  intro Y hY q hqInst χ hqT u hu huX A B hYA hAB hBY
  have hA : 0 ≤ A := ((Real.exp_pos _).trans_le (hY.trans hYA)).le
  have hB : 0 ≤ B := hA.trans hAB
  exact hL Y hY q χ hqT u hu huX ⌊A⌋₊ ⌊B⌋₊ (Nat.floor_le_floor hAB)
    (hYA.trans (Nat.lt_floor_add_one A).le) ((Nat.floor_le hB).trans hBY)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_long_roughBand_shifted_power_bound_radius {a CRadius : ℝ}
    (ha : 0 < a) (hRadius : 0 < CRadius) (T S Bsave : ℝ) :
    ∃ B0 : ℝ, 0 < B0 ∧ ∀ᶠ L : ℝ in atTop,
      ∀ Y : ℝ, Real.exp (a*L) ≤ Y →
      ∀ (q : ℕ) [NeZero q] (χ : DirichletCharacter ℂ q), (q : ℝ) ≤ L^T →
      ∀ t σ : ℝ, L^B0 ≤ |t| → |t| ≤ Real.exp (CRadius*L) → |σ| ≤ L^S →
      ∀ A B : ℝ, Y ≤ A → A ≤ B → B ≤ 2*Y →
        ‖∑ i ∈ roughBand A B (Real.exp (Real.sqrt L)),
            harmonicMellinWeight (t+σ) i*χ (i : ZMod q)‖ ≤ L^(-Bsave) := by
  obtain ⟨Braw,hBraw,hraw⟩ := eventually_long_roughBand_harmonic_power_bound_radius ha hRadius T Bsave
  let M := max Braw S
  have hM : 0 < M := hBraw.trans_le (le_max_left _ _)
  refine ⟨M+1,by linarith,?_⟩
  have hshift := eventually_exp_neg_rpow_mul_rpow_le
    (by norm_num : (0 : ℝ) < 1) hRadius S 0
  have hlarge := (Real.tendsto_exp_atTop.comp
    (tendsto_id.const_mul_atTop hRadius)).eventually_ge_atTop (2 : ℝ)
  filter_upwards [hraw,hshift,hlarge,eventually_ge_atTop (2 : ℝ)]
    with L hbound hshiftL heLarge hL2
  intro Y hY q hqInst χ hqT t σ htlow htup hσ A B hYA hAB hBY
  have hL : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hshift' : L^S ≤ Real.exp (CRadius*L) := by
    simp only [Real.rpow_one,neg_mul,neg_zero,Real.rpow_zero] at hshiftL
    have hm := mul_le_mul_of_nonneg_left hshiftL (Real.exp_pos (CRadius*L)).le
    have he : Real.exp (CRadius*L)*Real.exp (-(CRadius*L)) = 1 := by
      rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
    simpa only [← mul_assoc,he,one_mul,mul_one] using hm
  have hσM : |σ| ≤ L^M := hσ.trans
    (Real.rpow_le_rpow_of_exponent_le hL (le_max_right _ _))
  have htM : 2*L^M ≤ |t| := by
    calc
      _ ≤ L*L^M := mul_le_mul_of_nonneg_right hL2 (by positivity)
      _ = L^(M+1) := by rw [Real.rpow_add hL0,Real.rpow_one]; ring
      _ ≤ |t| := htlow
  have htri : |t| ≤ |t+σ|+|σ| := by
    have hh := abs_add_le (t+σ) (-σ)
    simpa only [add_neg_cancel_right,abs_neg] using hh
  have hulow : L^Braw ≤ |t+σ| := by
    have hp : L^Braw ≤ L^M := Real.rpow_le_rpow_of_exponent_le hL (le_max_left _ _)
    linarith
  have huexp : |t+σ| ≤ (Real.exp (CRadius*L))^2 := by
    have he : 2 ≤ Real.exp (CRadius*L) := heLarge
    have hh := abs_add_le t σ
    have hs := hσ.trans hshift'
    nlinarith
  exact hbound Y hY q χ hqT (t+σ) hulow huexp A B hYA hAB hBY
end Bounty
end
section
open scoped Classical
namespace Bounty
section History
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g, ∀ p : ↥(P g), NeZero p.val]
  (C : Fin n → Fin N → Finset (Fin J)) (aux : ∀ j, PhysicalAuxLabels P (C j))
  (L : Fin (n + 1) → PhysicalMarkLists P J ell)
  (σ τ : Fin n → PhysicalPermutations (Fin N) J ell)
  (k : Fin n → ℤ) (β : (g : Fin N) → ↥(P g) → ℝ)
  (V : Fin N → ℝ) (ρ : ℝ) (hV : ∀ g, V g ≠ 0)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (retention : Fin (n + 1) → ℝ)
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
  (cut : ℕ → Fin N → Finset (Fin J))
  (hencode : ∀ i, PhysicalMarkRowEncoding C (physicalSelectedFineTag n i) (cut i) (cut (i + 1)))
include hP hdis hencode
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_fine_row_intertwines (i : ℕ)
    (F : FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B → ℂ)
    (s : PhysicalBoundedMarkState P J ell B) :
    physicalSelectedFineRow C aux L σ τ k β V ρ hV ω retention i
      (F ∘ physicalBoundedMarkEncode (cut (i + 1))) s =
    physicalSelectedFineFullRow C aux L σ τ k β V ρ ω retention cut i F
      (physicalBoundedMarkEncode (cut i) s) := by
  unfold physicalSelectedFineRow physicalSelectedFineFullRow
  rw [← physical_observed_mark_row_intertwines C k ω β retention ρ V hV hP hdis
    (physicalSelectedFineTag n i) (cut i) (cut (i + 1)) (hencode i)
    (fun o y => if physicalSelectedFineEncodedTest C aux L σ τ cut i o y then F y else 0) s]
  apply congrArg (fun K => physicalObservedMarkRow C k ω β retention ρ V hV (physicalSelectedFineTag n i) K s)
  funext o t
  simp only [Function.comp_apply,
    physical_selected_fine_encoded_test_iff C aux L σ τ cut i o t]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_fine_history_intertwines (steps : ℕ)
    (F : FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B → ℂ) :
    finiteRowComposition (S := fun _ => PhysicalBoundedMarkState P J ell B)
      (physicalSelectedFineRow C aux L σ τ k β V ρ hV ω retention) steps
      (F ∘ physicalBoundedMarkEncode (cut steps)) =
    finiteRowComposition (S := fun _ =>
      FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B)
      (physicalSelectedFineFullRow C aux L σ τ k β V ρ ω retention cut) steps F ∘
        physicalBoundedMarkEncode (cut 0) := by
  apply finite_row_composition_intertwines
  intro i F
  funext s
  exact physical_selected_fine_row_intertwines C aux L σ τ k β V ρ hV ω retention
    hP hdis cut hencode i F s
end History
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
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PhysicalSelectedData {N J n : ℕ} (P : Fin N → Finset ℕ) (ell : ℕ)
    (C : Fin n → Fin N → Finset (Fin J)) :=
  (∀ j, PhysicalAuxLabels P (C j)) × (Fin (n + 1) → PhysicalMarkLists P J ell) ×
    (Fin n → PhysicalPermutations (Fin N) J ell) ×
    (Fin n → PhysicalPermutations (Fin N) J ell)
section Fine
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSelectedDataTest (d : PhysicalSelectedData P ell C)
    (o : ℕ → PhysicalMarkObservation P ell C)
    (t : ℕ → PhysicalBoundedMarkState P J ell B) : Prop :=
  ∀ i < 4 * n + 1, physicalSelectedFineTest C d.1 d.2.1 d.2.2.1 d.2.2.2 i (o i) (t i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_data_unique {d e : PhysicalSelectedData P ell C}
    (o : ℕ → PhysicalMarkObservation P ell C)
    (t : ℕ → PhysicalBoundedMarkState P J ell B)
    (hd : physicalSelectedDataTest C d o t) (he : physicalSelectedDataTest C e o t) : d = e := by
  obtain ⟨ha, hL, hσ, hτ⟩ := physical_selected_fine_data_unique C o t hd he
  exact Prod.ext ha (Prod.ext hL (Prod.ext hσ hτ))
end Fine
end Bounty
end
section
open Finset Filter
open scoped Classical
namespace Bounty
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem pair_lattice_error_scale {L θ X Y : ℝ} (hL : 0 ≤ L)
    (hθ : 10*θ ≤ 1/20) (hX : X ≤ Real.exp ((27/50 : ℝ)*L))
    (hY : Y ≤ Real.exp ((27/50 : ℝ)*L)) :
    ((Real.exp (θ*L))^(10 : ℝ))^3 * (Real.exp ((1/20 : ℝ)*L))^2 +
      (X+Y)*((Real.exp (θ*L))^(10 : ℝ))^2 * Real.exp ((1/20 : ℝ)*L) ≤
        3*Real.exp ((69/100 : ℝ)*L) := by
  have hz : (Real.exp (θ*L))^(10 : ℝ) = Real.exp (10*θ*L) := by
    rw [← Real.exp_mul]
    congr 1
    ring
  have hfirst : ((Real.exp (θ*L))^(10 : ℝ))^3 * (Real.exp ((1/20 : ℝ)*L))^2 =
      Real.exp ((30*θ+1/10)*L) := by
    rw [hz, pow_succ, pow_two, pow_two]
    simp only [← Real.exp_add]
    congr 1
    ring
  have hsecond : ((Real.exp (θ*L))^(10 : ℝ))^2 * Real.exp ((1/20 : ℝ)*L) =
      Real.exp ((20*θ+1/20)*L) := by
    rw [hz, pow_two]
    simp only [← Real.exp_add]
    congr 1
    ring
  have h1 : Real.exp ((30*θ+1/10)*L) ≤ Real.exp ((69/100 : ℝ)*L) := by
    apply Real.exp_le_exp.mpr
    apply mul_le_mul_of_nonneg_right _ hL
    linarith
  have h2 : (X+Y)*Real.exp ((20*θ+1/20)*L) ≤ 2*Real.exp ((69/100 : ℝ)*L) := by
    calc
      _ ≤ (2*Real.exp ((27/50 : ℝ)*L))*Real.exp ((20*θ+1/20)*L) :=
        mul_le_mul_of_nonneg_right (by linarith) (Real.exp_pos _).le
      _ = 2*Real.exp ((20*θ+59/100)*L) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonneg_right (by linarith) hL)) (by norm_num)
  rw [hfirst, mul_assoc (X+Y), hsecond]
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_pair_lattice_profile_small (C D : ℝ) :
    ∀ᶠ L : ℝ in Filter.atTop,
      C*L*Real.exp (-(31/100 : ℝ)*L) ≤ L^(-D) := by
  filter_upwards [eventually_linear_exponential_profile_le_rpow
    (by norm_num : (0 : ℝ) < 31/100) (by norm_num : (0 : ℝ) < 31/100) 0 C D] with L hL
  simpa only [zero_mul, zero_add] using hL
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
variable [∀ g, ∀ p : ↥(P g), NeZero p.val]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hstep hcompat hlist hP hdis hk in
theorem physical_selected_fine_adjacent_normalization (hρ : ρ ≠ 0) :
    ((∏ g, ∏ s : PhysicalSlots J ell, β g (L 0 g s) / V g : ℝ) : ℂ) *
      finiteRowComposition (S := fun _ => PhysicalBoundedMarkState P J ell B)
        (physicalSelectedFineRow (B := B) C aux L σ τ k β V ρ hV ω retention)
        (4 * n + 1) physicalEmptyMemoryTerminal (physicalInitialMarkState B (L 0)) =
    (∏ i ∈ range (2 * n + 1), physicalSelectedCoarseScalar C aux L σ ω i) *
      (ghostPhaseCappedHistory
        (fun p : PhysicalPrime P => fun j =>
          globalBirthFiniteActivity (physicalGroupBareFiniteActivity L p.1) j p.2)
        (fun p => physicalResidueAbsoluteHit a p.1 p.2)
        (fun _ j => 1 - retention (globalBirthFiniteIndex n j))
        (fun p => β p.1 p.2) (fun p => V p.1)
        (fun _ => B) (fun _ => B) n : ℂ) := by
  rw [physical_selected_fine_path_eq_adjacent C aux k L a σ τ hstep hcompat
    hlist hP hdis hk β V ρ hV B ω retention, mul_left_comm]
  congr 1
  exact physical_joint_adjacent_normalized_eq_capped_absolute C aux k L a σ τ hstep
    hcompat hlist hP hdis hk β (fun _ j => 1 - retention j) V (fun _ => ρ) hV B
      (fun _ => hρ)
end ResiduePath
end Bounty
end
section
namespace Bounty
section Schedule
variable {N m : ℕ} {P : Fin N → Type*} [∀ g, Fintype (P g)]
  (n : (g : Fin N) → P g → ℕ) [∀ g p, NeZero (n g p)] {M : Fin N → ℕ}
  (S : Fin m → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*) [∀ k c, Fintype (A k c)]
  (Δ D : ∀ k c, A k c → Fin N → ℤ)
  (phase : ∀ (tag : Option (Fin (m + 1) ⊕ Fin m))
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B),
    FullPermutationMixedEvent n S B A Δ D tag x → ℂ)
  (ω : ∀ k c, A k c → ℝ) (μ : (g : Fin N) → P g → ℝ)
  (q : Fin (m + 1) → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
end Schedule
end Bounty
end
section
namespace Bounty
open Finset Real
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_positive_buchstab_mesh_parameters (Kpre Cbal : ℝ) (hCbal : 0 ≤ Cbal) :
    ∃ κ q b : ℝ, ∃ h N : ℕ, ∃ M : Fin N → ℝ,
      0 < κ ∧ κ ≤ 1/50 ∧ q = 1/2-κ ∧ 0 < q ∧ q < 1/2 ∧
      0 < b ∧ b < q ∧ 1 ≤ h ∧ Even h ∧ b*(4*(h : ℝ)+2) < 1/2 ∧
      Cbal*κ ≤ shiftedSieveRatioConstant/16 ∧ 0 < N ∧
      (∀ i : Fin N,
        reciprocalGrid b q N (i : ℕ) < reciprocalGrid b q N ((i : ℕ)+1) ∧ 0 < M i ∧
        ∀ α ∈ Set.Icc (reciprocalGrid b q N (i : ℕ)) (reciprocalGrid b q N ((i : ℕ)+1)),
          buchstabDensity (reciprocalGrid b q N (i : ℕ)) (1-α) ≤ M i) ∧
      (∑ i : Fin N, M i*log (reciprocalGrid b q N ((i : ℕ)+1)/reciprocalGrid b q N (i : ℕ))) ≤
        buchstabDensity b 1-1+1/16 ∧
      shiftedSieveRatioConstant/2 <
        shiftedSieveRatioConstant*(Mertens.primeProductLimitConstant/b)*(1-Kpre*exp (-(h : ℝ))) -
          shiftedSieveRatioConstant*
            (∑ i : Fin N, M i*log (reciprocalGrid b q N ((i : ℕ)+1)/reciprocalGrid b q N (i : ℕ))) -
          Cbal*κ := by
  have hS : 0 < shiftedSieveRatioConstant :=
    lt_of_lt_of_le zero_lt_one shifted_sieve_ratio_constant_bounds.1
  let κ : ℝ := min (1/50) (shiftedSieveRatioConstant/(16*(Cbal+1)))
  have hκ : 0 < κ := by dsimp [κ]; positivity
  have hκmax : κ ≤ 1/50 := min_le_left _ _
  have hκloss : Cbal*κ ≤ shiftedSieveRatioConstant/16 := by
    have he : κ*(16*(Cbal+1)) ≤ shiftedSieveRatioConstant :=
      (le_div_iff₀ (by positivity : 0 < 16*(Cbal+1))).mp (min_le_right _ _)
    nlinarith
  let q : ℝ := 1/2-κ
  have hq : 0 < q := by dsimp [q]; linarith
  have hqhalf : q < 1/2 := by dsimp [q]; linarith
  obtain ⟨b,h,hb,hbq,hh,heven,hlevel,hgap⟩ := exists_positive_buchstab_subtraction Kpre hq
  obtain ⟨N,hN,M,hbins,hsum⟩ := exists_buchstab_upper_mesh_density_bound hb hbq hqhalf.le
    (show (0 : ℝ)<1/16 by norm_num)
  refine ⟨κ,q,b,h,N,M,hκ,hκmax,rfl,hq,hqhalf,hb,hbq,hh,heven,hlevel,hκloss,hN,hbins,hsum,?_⟩
  have hgapS := mul_lt_mul_of_pos_left hgap hS
  have hsumS := mul_le_mul_of_nonneg_left hsum hS.le
  nlinarith
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem half_error_density_slack {R ε : ℝ} (hε : 0 < ε) :
    let η := ε / (2 * (|R| + 1))
    0 < η ∧ R * η ≤ ε / 2 := by
  have hd : 0 < 2 * (|R| + 1) := by positivity
  refine ⟨div_pos hε hd, ?_⟩
  have hη : 0 ≤ ε / (2 * (|R| + 1)) := (div_pos hε hd).le
  calc
    R * (ε / (2 * (|R| + 1))) ≤ (|R| + 1) * (ε / (2 * (|R| + 1))) :=
      mul_le_mul_of_nonneg_right (by linarith [le_abs_self R]) hη
    _ = ε / 2 := by field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem arithmetic_window_cofactor_product_bounds {L : ℝ} (hL : 0 ≤ L)
    {p m u : ℕ} (hu : u ∈ arithmeticProductWindow 1 (Real.exp L))
    (hprod : p * m = 2 * u + 1) :
    0 < m ∧ 2 * Real.exp L ≤ (p : ℝ) * (m : ℝ) ∧
      (p : ℝ) * (m : ℝ) ≤ 33 * Real.exp L := by
  have hw := (mem_arithmeticProductWindow_iff (by norm_num : (1 : ℕ) ≠ 0) (Real.exp L)).mp hu
  simp only [one_mul] at hw
  have he : 1 ≤ Real.exp L := Real.one_le_exp hL
  have hp : (p : ℝ) * (m : ℝ) = 2 * (u : ℝ) + 1 := by exact_mod_cast hprod
  refine ⟨?_, ?_, ?_⟩
  · by_contra hm
    have hm0 : m = 0 := by omega
    simp [hm0] at hprod
  · nlinarith [hw.1]
  · nlinarith [hw.2]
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
    (code : BirthForestCode (Fintype.card (FullMixedBirthAddress S B steps)))
end Owner
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_majorant_smooth_partition {y : TypeIIShiftIndex} {L U V E : ℝ}
    (hL : 0 < L) (hU : 0 < U) (hV : 0 < V) (hE : 0 < E)
    (hUV : 4 ≤ U * V) (hk : y.1.1 ≠ 0)
    (hm : (y.2.1.1 : ℝ) ∈ Set.Icc U (2 * U))
    (hm' : (y.2.2.1 : ℝ) ∈ Set.Icc U (2 * U))
    (hz : y.1.2 = y.2.2.1 * y.2.1.2)
    (hne : typeIIEMajorant (L ^ 88) (typeIIRealE y / E) *
      typeIINMajorant (typeIIRealN y / V) ≠ 0) :
    ∑ j ∈ range (⌈Real.logb 2 (192 * L ^ 88)⌉₊ + 1),
      typeIISmoothDyadic ((y.1.2 : ℝ) / (U ^ 2 * V / (16 * E) * 2 ^ j)) = 1 := by
  let Z₀ := U ^ 2 * V / (16 * E)
  have hZ₀ : 0 < Z₀ := by dsimp only [Z₀]; positivity
  have hr := typeII_majorant_cross_scale_range hL hU hV hE hUV hk hm hm' hz hne
  have hlo : 1 ≤ (y.1.2 : ℝ) / Z₀ := (le_div_iff₀ hZ₀).mpr (by simpa using hr.1.le)
  have hhi : (y.1.2 : ℝ) / Z₀ ≤ 192 * L ^ 88 := by
    apply (div_le_iff₀ hZ₀).mpr
    calc
      (y.1.2 : ℝ) ≤ 12 * U ^ 2 * V * L ^ 88 / E := hr.2.le
      _ = (192 * L ^ 88) * Z₀ := by dsimp only [Z₀]; ring
  calc
    _ = ∑ j ∈ range (⌈Real.logb 2 (192 * L ^ 88)⌉₊ + 1),
        typeIISmoothDyadic (((y.1.2 : ℝ) / Z₀) / 2 ^ j) := by
      apply sum_congr rfl
      intro j hj
      congr 1
      dsimp only [Z₀]
      ring
    _ = 1 := typeII_smooth_dyadic_partition_log hlo hhi
end Bounty
end
section
open Finset Filter MeasureTheory Real
namespace Bounty
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section
variable {I S G : Type*} [Fintype I] [Fintype S] [Fintype G]
    [DecidableEq S] [DecidableEq G]
    {Ps : S → Finset ℕ} {P : G → Finset ℕ} {J ell B : ℕ}
    [∀ p : PhysicalPrime Ps, NeZero p.2.val] [∀ g (p : P g), NeZero p.val]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_gated_clean_pattern_projected_pairing
    (initial : ∀ g, Finset (P g)) (V : G → ℝ) (b : ∀ g, P g → ℝ)
    (C : I → G → Finset (Fin J)) (ζ θ ρ : ℝ) (k : ℤ)
    (K : ∀ i, RepeatedBigLists P J ell → RepeatedBigLists P J ell →
      PhysicalAuxLabels P (C i) → ℂ)
    (Vs : S → ℝ) (hVs : ∀ s, 0 < Vs s) (q : ℝ)
    (ν : ∀ g, P g → ℝ)
    (sourceGate targetGate : PhysicalSmallBigState Ps J ell
      (CleanFullMemoryState P J ell B) → ℂ)
    (hsg : ∀ s (τ : FullActiveSlotPermutations (fun _ : G => J + ell)),
      sourceGate (s.1, fullActivePermutation τ s.2) = sourceGate s)
    (htg : ∀ s (τ : FullActiveSlotPermutations (fun _ : G => J + ell)),
      targetGate (s.1, fullActivePermutation τ s.2) = targetGate s)
    (u f : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B) → ℂ)
    (hf : ∀ s, ProductMemorySymmetric (fun x => targetGate (s,x) * f (s,x)))
    (hPs : ∀ s p, p ∈ Ps s → 0 < p) (hP : ∀ g p, p ∈ P g → 0 < p) :
    let W : CleanFullMemoryState P J ell B → ℝ := productMemoryWeight (fun g => tiltedPhysicalBirthLaw V g (b g)) (fun g z => ν g z.1)
    (∑ s, (physicalSmallBigMeasure Vs W s : ℂ) * (starRingEnd ℂ) (u s) *
      physicalSmallBigBigAverage (physicalMixedGatedCleanPatternAction initial V b C ζ θ ρ k K
        Vs q sourceGate targetGate (physicalSmallBigBigAverage f)) s) =
      ∑ d, ∑ r, ∑ x, (W x : ℂ) *
        (starRingEnd ℂ) (physicalSmallBigCondition Vs q (fun s => sourceGate s * u s) d x r) *
        cleanFullMemoryActiveMap (cleanFullMemoryInitialPatternEventAction initial V b C ζ θ ρ k
          (fun i => canonicalMixedEdgeD (C i) d) K d
          (cleanFullMemoryActiveMap (physicalSmallBigCondition Vs q (fun s => targetGate s * f s) d))) x r := by
  intro W
  let smallAux : PhysicalAuxLabels Ps (fun _ => (∅ : Finset (Fin J))) :=
    fun _ j => False.elim (notMem_empty j.val j.property)
  have hp := physical_small_big_big_projected_pairing
    (Ps := Ps) (P := fun g => ↥(P g))
    (Z := fun g => UnrestrictedResidueParticle (fun p : P g => p.val))
    (J := J) (ell := ell) (M := fun _ => J + ell) (B := B) Vs q
    (fun g => tiltedPhysicalBirthLaw V g (b g)) (fun g z => ν g z.1)
    sourceGate targetGate hsg htg
    (physicalMixedGatedCleanPatternAction initial V b C ζ θ ρ k K Vs q sourceGate targetGate)
    (fun d f x r => ∑ i, physicalMixedCleanInitialAction initial V b (C i) ζ θ ρ k (K i) d f x r)
    (fun u f => physical_mixed_gated_clean_pattern_pairing initial V b C ζ θ ρ k K
      Vs hVs q W smallAux sourceGate targetGate u f) u f
  refine hp.trans ?_
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro r _
  apply sum_congr rfl
  intro x _
  have he := congrFun (congrFun (physical_mixed_clean_pattern_projected_reencode initial V b C
    ζ θ ρ k K d (physicalSmallBigCondition Vs q (fun s => targetGate s * f s) d)
    (fun rs => physical_small_big_condition_memory_symmetric Vs q _ hf d rs) hPs hP) x) r
  have he' := congrArg (fun z : ℂ => (W x : ℂ) *
      (starRingEnd ℂ) (physicalSmallBigCondition Vs q (fun s => sourceGate s * u s) d x r) * z) he
  dsimp only [cleanFullMemoryActiveMap, W] at he' ⊢
  exact he'
end
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section
variable {G : Type} {P : G → Finset ℕ} {J ell B : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_repeated_labels_canonical
    (C : G → Finset (Fin J)) (x : CleanFullMemoryState P J ell B) :
    (cleanFullMemoryEquiv P J ell B
      ((fullActivePermutation (cleanPhysicalSlotChange C)).symm x)).2.2.1 =
      physicalMixedRepeatedLabels C x := by
  funext g j
  change (x g).1 ((physicalFullSlotIndex (C g)).symm
    (finSumFinEquiv.symm (finSumFinEquiv j))) = _
  rw [Equiv.symm_apply_apply]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_repeated_labels_reassemble
    (C : G → Finset (Fin J)) (x : CleanFullMemoryState P J ell B)
    (y : ProductBoundedOrderedState (fun g => ↥(P g))
      (fun g => UnrestrictedResidueParticle (fun p : P g => p.val))
      (fun g => (physicalFullSharedIndices (ell := ell) (C g))ᶜ.card) B) :
    physicalMixedRepeatedLabels C
      ((productActiveMemorySplit (fun g => physicalFullSharedIndices (ell := ell) (C g)) B).symm
        ((productActiveMemorySplit (fun g => physicalFullSharedIndices (ell := ell) (C g)) B x).1, y)) =
      repeatedBigFill C (physicalMixedRepeatedLabels C x)
        (cleanFullFreshEquiv P C (physicalCleanFreshEquiv (fun g => ↥(P g)) C
          (fun g => (y g).1))) := by
  let z := (fullActivePermutation (cleanPhysicalSlotChange C)).symm x
  let N := fun g => (y g).2.1
  let p := fun g j => ((y g).2.2 j).1
  let r := fun g j => ((y g).2.2 j).2
  let source := (cleanFullMemoryEquiv P J ell B z).2.2.1
  let fresh := physicalCleanFreshEquiv (fun g => ↥(P g)) C (fun g => (y g).1)
  have hs : (productActiveMemorySplit (cleanFullSharedSlots C) B
      (cleanFullMemoryState N p source r)).1 =
      (productActiveMemorySplit (cleanFullSharedSlots C) B z).1 := by
    funext g i
    change (z g).1 (finSumFinEquiv (finSumFinEquiv.symm _)) = _
    rw [Equiv.apply_symm_apply]
    rfl
  have hc := cleanFullMemoryState_reassemble_fill C N p source r fresh
  rw [hs] at hc
  have hp := physical_clean_reassemble_fresh C z (fun g => (y g).2) (fun g => (y g).1)
  have hz : fullActivePermutation (cleanPhysicalSlotChange C) z = x :=
    Equiv.apply_symm_apply _ _
  rw [hz] at hp
  change _ = fullActivePermutation (cleanPhysicalSlotChange C)
    ((productActiveMemorySplit (cleanFullSharedSlots C) B).symm
      ((productActiveMemorySplit (cleanFullSharedSlots C) B z).1,
        fun g => (fresh g, (⟨N g, fun j => ⟨p g j, r g j⟩⟩ :
          BoundedOrderedTuple (UnrestrictedResidueParticle (fun p : P g => p.val)) B)))) at hp
  rw [hc] at hp
  rw [hp, clean_full_memory_physical_encoding]
  have hsource : source = physicalMixedRepeatedLabels C x :=
    physical_mixed_repeated_labels_canonical C x
  rw [hsource]
  funext g j
  change repeatedBigFill C (physicalMixedRepeatedLabels C x)
    (cleanFullFreshEquiv P C fresh) g
    (physicalFullSlotIndex (C g) ((physicalFullSlotIndex (C g)).symm j)) = _
  rw [Equiv.apply_symm_apply]
end
section
variable
  {S G : Type}
  [sharedInstance1 : Fintype S]
  [sharedInstance2 : Fintype G]
  [sharedInstance3 : DecidableEq G]
  {Ps : S → Finset ℕ}
  {P : G → Finset ℕ}
  {J ell B : ℕ}
  (C : G → Finset (Fin J))
include S G sharedInstance1 sharedInstance2 sharedInstance3 Ps P J ell B C
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_repeated_labels_event_target
     (k : ℤ) (a : PhysicalAuxLabels P C)
    (d : PhysicalSharedLists Ps J) (x : CleanFullMemoryState P J ell B)
    (e : PhysicalSmallBigFullEvent (fun g (p : P g) => p.val)
      (fun g => physicalFullSharedIndices (ell := ell) (C g)) B
      (fun d c => physicalMixedEdgeDelta C k d c a)
      (fun d c => physicalMixedEdgeD C d c a) d x) :
    physicalMixedRepeatedLabels C
      (physicalSmallBigFullTarget (fun g (p : P g) => p.val)
        (fun g => physicalFullSharedIndices (ell := ell) (C g)) B
        (fun d c => physicalMixedEdgeDelta C k d c a)
        (fun d c => physicalMixedEdgeD C d c a) d x e) =
      repeatedBigFill C (physicalMixedRepeatedLabels C x)
        (cleanFullFreshEquiv P C (physicalCleanFreshEquiv (fun g => ↥(P g)) C (fun g =>
          (unrestrictedJointEventTarget (fun g (p : P g) => p.val)
            (physicalMixedEdgeDelta C k d
              (productActiveMemorySplit (fun g => physicalFullSharedIndices (ell := ell) (C g)) B x).1 a)
            (physicalMixedEdgeD C d
              (productActiveMemorySplit (fun g => physicalFullSharedIndices (ell := ell) (C g)) B x).1 a)
            (fun g => (physicalFullSharedIndices (ell := ell) (C g))ᶜ.card) B
            (productActiveMemorySplit (fun g => physicalFullSharedIndices (ell := ell) (C g)) B x).2
            e.2 g).1))) :=
  physical_mixed_repeated_labels_reassemble C x _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_clean_prefix_phase_eq_labels
     (ζ θ : ℝ) (k : ℤ)
    (K : RepeatedBigLists P J ell → RepeatedBigLists P J ell → PhysicalAuxLabels P C → ℂ)
    (a : PhysicalAuxLabels P C) (d : PhysicalSharedLists Ps J)
    (x : CleanFullMemoryState P J ell B) (r : PhysicalResidues Ps)
    (e : PhysicalSmallBigFullEvent (fun g (p : P g) => p.val)
      (fun g => physicalFullSharedIndices (ell := ell) (C g)) B
      (fun d c => physicalMixedEdgeDelta C k d c a)
      (fun d c => physicalMixedEdgeD C d c a) d x) :
    let source := physicalMixedRepeatedLabels C x
    let target := physicalMixedRepeatedLabels C
      (physicalSmallBigFullTarget (fun g (p : P g) => p.val)
        (fun g => physicalFullSharedIndices (ell := ell) (C g)) B
        (fun d c => physicalMixedEdgeDelta C k d c a)
        (fun d c => physicalMixedEdgeD C d c a) d x e)
    let cp := (productActiveMemorySplit (fun g => physicalFullSharedIndices (ell := ell) (C g)) B x).1
    physicalMixedCleanPrefixPhase C ζ θ k K a d x r e =
      if repeatedBigAuxAvoids C a source ∧ repeatedBigAuxAvoids C a target then
        K source target a * physicalPhase ζ (physicalMixedSharedD C d cp a) *
          physicalReturnPhase θ (physicalMixedBigStep C k cp a * (physicalSharedProduct d : ℕ))
      else 0 := by
  dsimp only
  unfold physicalMixedCleanPrefixPhase
  rw [physical_mixed_repeated_labels_canonical]
  dsimp only
  rw [← physical_mixed_repeated_labels_event_target C k a d x e]
end
end Bounty
end
section
open Finset Classical
namespace Bounty
section
variable {S G : Type} [Fintype S] [Fintype G] [dG : DecidableEq G]
  {Ps : S → Finset ℕ} {P : G → Finset ℕ}
  [∀ g (p : P g), NeZero p.val] {J ell B : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit dG in
theorem physical_mixed_target_labels_reindex
    (C : G → Finset (Fin J)) (k : ℤ) (a : PhysicalAuxLabels P C)
    (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B))
    (τ : ∀ g, Equiv.Perm (Fin (s.2 g).2.1.val)) (e : PhysicalMixedCoefficientEvent C k a s) :
    physicalMixedRepeatedLabels C
      (physicalMixedCoefficientTarget C k a (s.1, productMemoryReindex s.2 τ)
        (physicalMixedCoefficientReindex C k a s τ e)).2 =
      physicalMixedRepeatedLabels C (physicalMixedCoefficientTarget C k a s e).2 := by
  funext g j
  exact congrFun (full_edge_reindex_active (fun g (p : P g) => p.val)
    (fun g => physicalFullSharedIndices (ell := ell) (C g)) B (fun _ => Unit)
    (fun c _ g => physicalMixedEdgeDelta C k (physicalSharedPrefix s.1.2) c a g)
    (fun c _ g => physicalMixedEdgeD C (physicalSharedPrefix s.1.2) c a g)
    s.2 τ e.2 g) ((physicalFullSlotIndex (C g)).symm j)
variable [DecidableEq S]
end
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_big_average_energy_le
    {S G : Type*} [Fintype S] [Fintype G] [DecidableEq G]
    {Ps : S → Finset ℕ} [∀ p : PhysicalPrime Ps, NeZero p.2.val]
    {P Z : G → Type*} [∀ g, Fintype (P g)] [∀ g, Fintype (Z g)]
    {J ell B : ℕ} {M : G → ℕ}
    (Vs : S → ℝ) (hVs : ∀ s, 0 < Vs s) (μ : ∀ g, P g → ℝ) (ν : ∀ g, Z g → ℝ)
    (hμ : ∀ g p, 0 ≤ μ g p) (hν : ∀ g z, 0 ≤ ν g z)
    (f : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P Z M B) → ℂ) :
    physicalSmallBigEnergy Vs (productMemoryWeight μ ν) (physicalSmallBigBigAverage f) ≤
      physicalSmallBigEnergy Vs (productMemoryWeight μ ν) f := by
  have h := physical_small_big_fiber_energy_le Vs hVs (productMemoryWeight μ ν)
    f (physicalSmallBigBigAverage f) 1
    (fun s => by
      have hh := fullActiveAverage_energy_le μ ν hμ hν (fun x => f (s,x))
      simp only [one_mul]
      convert hh using 1
      congr 2)
  simpa only [one_mul] using h
section
variable {S G : Type} [Fintype S] [Fintype G] [DecidableEq G]
  {Ps : S → Finset ℕ} {P : G → Finset ℕ} {J ell B : ℕ}
  (C : G → Finset (Fin J)) (k : ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedDirtyPhase
    (Ψ : ∀ a (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B)),
      PhysicalMixedCoefficientEvent C k a s → ℂ)
    (a : PhysicalAuxLabels P C)
    (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B))
    (e : PhysicalMixedCoefficientEvent C k a s) : ℂ :=
  if ¬ (∀ g, (e.2.2 g).1 = ∅ ∧ (e.2.2 g).2.1 = ∅) then Ψ a s e else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [DecidableEq G] in
theorem physical_mixed_dirty_phase_norm_le
    (Ψ : ∀ a (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B)),
      PhysicalMixedCoefficientEvent C k a s → ℂ) {H : ℝ} (hH : 0 ≤ H)
    (hΨ : ∀ a s e, ‖Ψ a s e‖ ≤ H) :
    ∀ a s e, ‖physicalMixedDirtyPhase C k Ψ a s e‖ ≤ H := by
  intro a s e
  unfold physicalMixedDirtyPhase
  by_cases hh : ¬ (∀ g, (e.2.2 g).1 = ∅ ∧ (e.2.2 g).2.1 = ∅)
  · rw [if_pos hh]
    exact hΨ a s e
  · rw [if_neg hh]
    simpa only [norm_zero] using hH
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_dirty_coefficient_action_eq
    (V : G → ℝ) (baseline : ∀ g, P g → ℝ) (ρ : ℝ) (Vs : S → ℝ) (q : ℝ)
    (initial : ∀ g, Finset (P g))
    (Ψ : ∀ a (s : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B)),
      PhysicalMixedCoefficientEvent C k a s → ℂ)
    (f : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B) → ℂ) :
    physicalMixedCoefficientAction C k V baseline ρ Vs q initial
      (physicalMixedDirtyPhase C k Ψ) f =
    fun s => ∑ a : PhysicalAuxLabels P C, (physicalAuxMass V C a : ℂ) *
      physicalSmallBigFullPhasedAction (fun g (p : P g) => p.val)
        (fun g => physicalFullSharedIndices (ell := ell) (C g)) B
        (fun d c g => physicalMixedEdgeDelta C k d c a g)
        (fun d c g => physicalMixedEdgeD C d c a g)
        (fun g => tiltedPhysicalBirthLaw V g (baseline g)) ρ V
        (fun c => physicalMixedBigStep C k c a) Vs q
        (fun y e => if ¬ (∀ g, (e.2.2 g).1 = ∅ ∧ (e.2.2 g).2.1 = ∅) then
          (if ∀ g i, (e.2.2 g).2.2.2 i ∉ initial g then Ψ a y e else 0) else 0) f s := by
  funext s
  simp only [physicalMixedCoefficientAction, physicalSmallBigFullPhasedAction,
    physicalSmallBigPhasedAction, physicalMixedDirtyPhase, mul_sum]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro e _
  split_ifs <;> rfl
end
end Bounty
end
section
open Finset MeasureTheory Filter
namespace Bounty
end Bounty
end
section
open Finset Filter MeasureTheory Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateFiniteCoarseMellinTest (L E : ℝ) (S : Finset ℕ) (ν : ℝ) (F : ℕ → ℕ → ℂ) : ℕ → ℕ → ℂ :=
  candidateBoxFiniteTest L E S
    (fun u => (u : ℂ)^(((2*Real.pi*ν : ℝ) : ℂ)*Complex.I) * ∑ m ∈ (2*u+1).divisors, F u m)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateFiniteMixedMellinIntegrand (c L q : ℝ) (r jStar : ℕ)
    (E B R : ℝ) (S : Finset ℕ) (F : ℕ → ℕ → ℂ) (ν : ℝ) : ℂ :=
  (exp L : ℂ)^(-((2*Real.pi*ν : ℝ) : ℂ)*Complex.I) * typeIIWindowFourier (L^B) ν *
    ∑ take ∈ (univ : Finset (Fin ((candidateQIndices c L).card*r) → Bool)).filter
      (fun take => ∀ i, candidateAllocationActive c L r jStar i = false → take i = false),
      ∫ ξ, candidateRetainedAllocationIntegrand c L q r jStar (log E)
        (candidateSmallPSet c L (R*exp L+1)) take (candidateFiniteCoarseMellinTest L E S ν F) ξ
        ∂activeAllocationBoxMeasure (candidateAllocationActive c L r jStar) L
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_finite_mixed_mellin_eq {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ (q : ℝ) (r jStar : ℕ) (E B R : ℝ) (S : Finset ℕ) (F : ℕ → ℕ → ℂ),
      (∀ u ∈ S, 0 < u ∧ (u : ℝ) ≤ R*exp L) → ∀ ν : ℝ,
      candidateFiniteMellinIntegrand c L q r jStar E B S F ν =
        candidateFiniteMixedMellinIntegrand c L q r jStar E B R S F ν := by
  filter_upwards [eventually_candidate_box_finite_retained_integrals hc] with L hL
  intro q r jStar E B R S F hS ν
  unfold candidateFiniteMellinIntegrand candidateFiniteMixedMellinIntegrand candidateFiniteCoarseMellinTest
  rw [finite_window_mellin_integrand_separated]
  congr 1
  calc
    _ = ∑ u ∈ S, candidateBoxRangeCoefficient c L q r jStar E L u *
        ((u : ℂ)^(((2*Real.pi*ν : ℝ) : ℂ)*Complex.I) * ∑ m ∈ (2*u+1).divisors, F u m) := by
      apply sum_congr rfl
      intro u hu
      exact mul_assoc _ _ _
    _ = _ := hL q r jStar E L (R*exp L) (S)
      (fun u => (u : ℂ)^(((2*Real.pi*ν : ℝ) : ℂ)*Complex.I) * ∑ m ∈ (2*u+1).divisors, F u m)
      hS
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIIMellinPhase (ν : ℝ) (n : ℕ) : ℂ :=
  (n : ℂ)^(((2*Real.pi*ν : ℝ) : ℂ)*Complex.I)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_mellin_phase_mul (ν : ℝ) (e h : ℕ) :
    typeIIMellinPhase ν (e*h) = typeIIMellinPhase ν e*typeIIMellinPhase ν h := by
  unfold typeIIMellinPhase
  simpa only [Nat.cast_mul,Complex.ofReal_natCast] using
    Complex.mul_cpow_ofReal_nonneg (Nat.cast_nonneg e : (0 : ℝ) ≤ e)
      (Nat.cast_nonneg h : (0 : ℝ) ≤ h) (((2*Real.pi*ν : ℝ) : ℂ)*Complex.I)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_mellin_phase_norm (ν : ℝ) {n : ℕ} (hn : 0 < n) :
    ‖typeIIMellinPhase ν n‖ = 1 := by
  unfold typeIIMellinPhase
  change ‖((n : ℝ) : ℂ)^(((2*Real.pi*ν : ℝ) : ℂ)*Complex.I)‖ = 1
  rw [Complex.norm_cpow_eq_rpow_re_of_pos (by exact_mod_cast hn)]
  simp
section
variable
  (T M N H S : Finset ℕ)
  (aE α β aH : ℕ → ℂ)
  (L X ν : ℝ)
  (hα : ∀ m, m ∉ M → α m = 0)
  (hβ : ∀ n, n ∉ N → β n = 0)
include T M N H S aE α β aH L X ν hα hβ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_mellin_divisor_typeII_masked  :
    (∑ e ∈ T, ∑ h ∈ H, aE e*aH h*candidateBoxFiniteTest L X S
      (fun u => typeIIMellinPhase ν u*∑ m ∈ (2*u+1).divisors, α m*β ((2*u+1)/m)) e h) =
      ∑ e ∈ T.filter (fun e : ℕ => X/L^88 ≤ (e : ℝ) ∧ (e : ℝ) ≤ X), ∑ n ∈ N,
        (aE e*typeIIMellinPhase ν e)*β n*
          typeIIInnerSum M H α (fun h => if e*h ∈ S then aH h*typeIIMellinPhase ν h else 0) e n := by
  classical
  rw [sum_filter]
  apply sum_congr rfl
  intro e he
  by_cases hr : X/L^88 ≤ (e : ℝ) ∧ (e : ℝ) ≤ X
  · simp only [candidateBoxFiniteTest,hr,true_and,if_true]
    have hrow := congrArg (fun z : ℂ => (aE e*typeIIMellinPhase ν e)*z)
      (shifted_divisor_typeII_row e M N H α β
        (fun h => if e*h ∈ S then aH h*typeIIMellinPhase ν h else 0) hα hβ)
    calc
      _ = (aE e*typeIIMellinPhase ν e)*
          ∑ h ∈ H, (if e*h ∈ S then aH h*typeIIMellinPhase ν h else 0)*
            ∑ m ∈ (2*e*h+1).divisors, α m*β ((2*e*h+1)/m) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro h hh
        by_cases hs : e*h ∈ S
        · simp only [hs,if_true,typeII_mellin_phase_mul]
          simp only [mul_assoc]
          ring
        · simp only [hs,if_false,mul_zero,zero_mul]
      _ = _ := by simpa only [mul_sum,mul_assoc] using hrow
  · simp only [candidateBoxFiniteTest,hr,false_and,if_false,mul_zero,sum_const_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_mellin_divisor_typeII_compatible
    (hcompat : ∀ e ∈ T, X/L^88 ≤ (e : ℝ) ∧ (e : ℝ) ≤ X →
      ∀ n ∈ N, ∀ m ∈ M, ∀ h ∈ H, m*n=2*e*h+1 → e*h ∈ S) :
    (∑ e ∈ T, ∑ h ∈ H, aE e*aH h*candidateBoxFiniteTest L X S
      (fun u => typeIIMellinPhase ν u*∑ m ∈ (2*u+1).divisors, α m*β ((2*u+1)/m)) e h) =
      ∑ e ∈ T.filter (fun e : ℕ => X/L^88 ≤ (e : ℝ) ∧ (e : ℝ) ≤ X), ∑ n ∈ N,
        (aE e*typeIIMellinPhase ν e)*β n*
          typeIIInnerSum M H α (fun h => aH h*typeIIMellinPhase ν h) e n := by
  rw [finite_mellin_divisor_typeII_masked T M N H S aE α β aH L X ν hα hβ]
  apply sum_congr rfl
  intro e he
  obtain ⟨he,hr⟩ := mem_filter.mp he
  apply sum_congr rfl
  intro n hn
  rw [typeII_inner_coarse_mask_eq M H S α (fun h => aH h*typeIIMellinPhase ν h) e n
    (hcompat e he hr n hn)]
end
end Bounty
end
section
open Finset Classical
namespace Bounty
section Ghost
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} [∀ g, Fintype (P g)]
    [∀ g, DecidableEq (P g)] {M : Fin N → ℕ}
    (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
    (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*)
    (Δ D : ∀ k c, A k c → Fin N → ℤ)
    (steps : List (Option (J ⊕ K))) (u : Fin steps.length) (j : J)
    (htag : steps.get u = some (.inl j))
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (history : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P))
    (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
    (sk : CoupledGhostSkeleton M B s)
    (μ : ∀ g, P g → ℝ) (q ρ v : ℝ) (V η : Fin N → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_ghost_skeleton_stage_le
    (hη : ∀ g, 0 ≤ η g) (hμ : ∀ g p, 0 ≤ μ g p) (hμatom : ∀ g p, μ g p ≤ η g) (hv : 0 ≤ v) :
    let d := fullMixedCommonSelectedCount M B steps code u
    (∑ births : CoupledGhostSamples M B s sk,
      if birthForestStageCondition
        (fullMixedCommonIndexStage M B steps) u.succ
        (fullMixedCommonHistoryWrite n S B A Δ D steps u s
          (fullMixedTaggedOwnerEvent n S B A Δ D steps u (some (.inl j)) htag s
            ((fullPermutationGhostBirthEquiv n S B A Δ D s j).symm ⟨sk, births⟩)) history) code then
        |coupledGhostJointEventWeight
          (fun g => physicalGhostRetention (n g) q ρ)
          (fun g => physicalGhostTermination (n g) q ρ)
          (fun g => physicalGhostBirth (n g) q ρ (V g))
          (fun g => unrestrictedResidueWeight (μ g)) M B s
          ((coupledGhostSkeletonEquiv M B s).symm ⟨sk, births⟩)| *
        productLengthLyapunov v
          (coupledGhostJointEventTarget M B s ((coupledGhostSkeletonEquiv M B s).symm ⟨sk, births⟩))
      else 0) ≤
    if ∀ g, d g ≤ (sk g).1.val then
      coupledGhostSkeletonAbsMass
        (fun g => physicalGhostRetention (n g) q ρ)
        (fun g => physicalGhostTermination (n g) q ρ) M B s sk *
        v ^ (∑ g, boundedGhostSkeletonOutputCount (M g) B (s g) (sk g).1 (sk g).2) *
        ∏ g, (|(1 - q) * V g / ρ| * η g) ^ d g *
          (|(1 - q) * V g / ρ| * ∑ p, μ g p) ^ ((sk g).1.val - d g)
    else 0 := by
  dsimp only
  let ord := fullMixedCommonGhostSampleOrder S B j steps u htag s sk
  let f := fullMixedCommonGhostSampleEmbedding S B j steps u htag s sk
  let owner := fullMixedCommonIndexStage M B steps
  let d := fullMixedCommonSelectedCount M B steps code u
  let root := fun g => |(1 - q) * V g / ρ| * ∑ p, μ g p
  let atom := fun g => |(1 - q) * V g / ρ| * η g
  rw [full_mixed_common_ghost_skeleton_stage_sum n S B A Δ D steps u s history code j htag sk]
  by_cases hs : birthForestStageSupport owner u.succ (ownerSampleSupport (f ∘ ord) owner u.succ history) code
  · dsimp only [owner, f, ord, Function.comp] at hs
    erw [if_pos hs]
    have hd : ∀ g, (univ.filter (fun i : Fin (sk g).1.val => code (f ⟨g, i⟩) ≠ none)).card = d g := by
      intro g
      exact owner_supported_selected_fiber_card (fun g => Fin (sk g).1.val) ord f owner u.succ
        (fun i => fullMixedCommonBirthGroup M B steps (fullMixedCommonBirthOrder M B steps i))
        (full_mixed_common_ghost_sample_owner S B j steps u htag s sk)
        (full_mixed_common_ghost_sample_group S B j steps u htag s sk) code history hs g
    have hcap : ∀ g, d g ≤ (sk g).1.val := by
      intro g
      rw [← hd g]
      exact (card_filter_le _ _).trans_eq (by simp only [card_univ, Fintype.card_fin])
    rw [if_pos hcap]
    have hvalid := owner_sample_support_anchors_valid (f ∘ ord)
      (full_mixed_common_ghost_sample_strictMono S B j steps u htag s sk)
      owner (full_mixed_common_index_stage_monotone M B steps) u.succ
      (fun i => full_mixed_common_ghost_sample_owner S B j steps u htag s sk (ord i)) history code hs
    have hcost := grouped_join_restricted_forest_cost_eq (fun g => Fin (sk g).1.val)
      ord f code history root atom d hvalid hd
    have hb := coupled_ghost_forest_continuation_le n μ q ρ V M B s sk ord
      (restrictedBirthCode (f ∘ ord) code) (fun i => (restrictedBirthAnchors (f ∘ ord) code history i).join)
      η hη hμ hμatom v 1 hv zero_le_one
      (fun births => productLengthLyapunov v
        (coupledGhostJointEventTarget M B s ((coupledGhostSkeletonEquiv M B s).symm ⟨sk, births⟩)))
      (fun _ => by simp only [one_mul]; exact le_rfl)
    rw [one_mul] at hb
    dsimp only [root, atom] at hcost
    refine le_trans (le_of_eq ?_) (le_trans hb (le_of_eq ?_))
    · apply sum_congr rfl
      intro births _
      dsimp only [f, ord, Function.comp]
      split_ifs <;> first | rfl | contradiction
    · congr 1
      convert hcost using 1
      · apply prod_congr rfl
        intro i _
        cases restrictedBirthCode (f ∘ ord) code i <;>
          cases (restrictedBirthAnchors (f ∘ ord) code history i).join <;> rfl
      · simp only [Fintype.card_fin, d]
  · dsimp only [owner, f, ord, Function.comp] at hs
    erw [if_neg hs]
    split_ifs
    · exact mul_nonneg
        (mul_nonneg (coupled_ghost_skeleton_abs_mass_nonneg _ _ _ _ _ _) (pow_nonneg hv _))
        (prod_nonneg fun g _ => mul_nonneg
          (pow_nonneg (mul_nonneg (abs_nonneg _) (hη g)) _)
          (pow_nonneg (mul_nonneg (abs_nonneg _) (sum_nonneg fun p _ => hμ g p)) _))
    · exact le_rfl
end Ghost
end Bounty
end
section
open Finset Classical
namespace Bounty
section Edge
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} [∀ g, Fintype (P g)]
    [∀ g, DecidableEq (P g)] {M : Fin N → ℕ}
    (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
    (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*)
    (Δ D : ∀ k c, A k c → Fin N → ℤ)
    (steps : List (Option (J ⊕ K))) (u : Fin steps.length) (k : K)
    (htag : steps.get u = some (.inr k))
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (history : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) → Option (Sigma P))
    (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
    (sk : FullActiveEdgeSkeleton n (S k) B (A k) (Δ k) (D k) s)
    (ω : ∀ c, A k c → ℝ) (μ : ∀ g, P g → ℝ) (ρ v : ℝ) (V η : Fin N → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_edge_skeleton_stage_le
    (hη : ∀ g, 0 ≤ η g) (hμ : ∀ g p, 0 ≤ μ g p) (hμatom : ∀ g p, μ g p ≤ η g) (hv : 0 ≤ v) :
    let d := fullMixedCommonSelectedCount M B steps code u
    (∑ fresh : FullActiveEdgeSamples n (S k) B (A k) (Δ k) (D k) s sk,
      if birthForestStageCondition
        (fullMixedCommonIndexStage M B steps) u.succ
        (fullMixedCommonHistoryWrite n S B A Δ D steps u s
          (fullMixedTaggedOwnerEvent n S B A Δ D steps u (some (.inr k)) htag s
            ((fullPermutationEdgeBirthEquiv n S B A Δ D s k).symm ⟨sk, fresh⟩)) history) code then
        |fullActiveEdgeEventWeight n (S k) B (A k) (Δ k) (D k) ω μ ρ V s ((fullActiveEdgeSkeletonEquiv n (S k) B (A k) (Δ k) (D k) s).symm ⟨sk, fresh⟩)| * productLengthLyapunov v (fullActiveEdgeEventTarget n (S k) B (A k) (Δ k) (D k) s ((fullActiveEdgeSkeletonEquiv n (S k) B (A k) (Δ k) (D k) s).symm ⟨sk, fresh⟩))
      else 0) ≤
    if ∀ g, d g ≤ ((S k g)ᶜ.card - (sk.2 g).2.1.card) then
      fullActiveEdgeSkeletonAbsMass n (S k) B (A k) (Δ k) (D k) ω ρ V s sk * v ^ (∑ g, unrestrictedSkeletonOutputCount (n g)
          (Δ k (productActiveMemorySplit (S k) B s).1 sk.1 g)
          (D k (productActiveMemorySplit (S k) B s).1 sk.1 g)
          (S k g)ᶜ.card B ((productActiveMemorySplit (S k) B s).2 g) (sk.2 g)) *
        ∏ g, η g ^ d g * (∑ p, μ g p) ^ (((S k g)ᶜ.card - (sk.2 g).2.1.card) - d g)
    else 0 := by
  dsimp only
  let ord := fullMixedCommonEdgeSampleOrder n S B k steps u htag (A k) (Δ k) (D k) s sk
  let f := fullMixedCommonEdgeSampleEmbedding n S B k steps u htag (A k) (Δ k) (D k) s sk
  let owner := fullMixedCommonIndexStage M B steps
  let d := fullMixedCommonSelectedCount M B steps code u
  rw [full_mixed_common_edge_skeleton_stage_sum n S B A Δ D steps u s history code k htag sk]
  by_cases hs : birthForestStageSupport owner u.succ (ownerSampleSupport (f ∘ ord) owner u.succ history) code
  · dsimp only [owner, f, ord, Function.comp] at hs
    erw [if_pos hs]
    have hd : ∀ g, (univ.filter (fun i : {i : Fin (S k g)ᶜ.card // i ∉ (sk.2 g).2.1} => code (f ⟨g, i⟩) ≠ none)).card = d g := by
      intro g
      exact owner_supported_selected_fiber_card (fun g => {i : Fin (S k g)ᶜ.card // i ∉ (sk.2 g).2.1}) ord f owner u.succ
        (fun i => fullMixedCommonBirthGroup M B steps (fullMixedCommonBirthOrder M B steps i))
        (full_mixed_common_edge_sample_owner n S B k steps u htag (A k) (Δ k) (D k) s sk)
        (full_mixed_common_edge_sample_group n S B k steps u htag (A k) (Δ k) (D k) s sk) code history hs g
    have hcap : ∀ g, d g ≤ ((S k g)ᶜ.card - (sk.2 g).2.1.card) := by
      intro g
      rw [← hd g]
      have h := card_filter_le (s := (univ : Finset ({i : Fin (S k g)ᶜ.card // i ∉ (sk.2 g).2.1})))
        (p := fun i => code (f ⟨g, i⟩) ≠ none)
      simpa only [card_univ, Fintype.card_subtype_compl, Fintype.card_fin, Fintype.card_coe] using h
    rw [if_pos hcap]
    have hvalid := owner_sample_support_anchors_valid (f ∘ ord)
      (full_mixed_common_edge_sample_strictMono n S B k steps u htag (A k) (Δ k) (D k) s sk)
      owner (full_mixed_common_index_stage_monotone M B steps) u.succ
      (fun i => full_mixed_common_edge_sample_owner n S B k steps u htag (A k) (Δ k) (D k) s sk (ord i)) history code hs
    have hb := full_edge_grouped_restricted_continuation_le n (S k) B (A k) (Δ k) (D k) ω μ ρ V s sk ord
      f code history d hvalid hd
      η hη hμ hμatom v 1 hv zero_le_one
      (fun fresh => productLengthLyapunov v (fullActiveEdgeEventTarget n (S k) B (A k) (Δ k) (D k) s ((fullActiveEdgeSkeletonEquiv n (S k) B (A k) (Δ k) (D k) s).symm ⟨sk, fresh⟩)))
      (fun _ => by simp only [one_mul]; exact le_rfl)
    rw [one_mul] at hb
    refine le_trans (le_of_eq ?_) hb
    apply sum_congr rfl
    intro fresh _
    dsimp only [f, ord, Function.comp]
    split_ifs <;> first | rfl | contradiction
  · dsimp only [owner, f, ord, Function.comp] at hs
    erw [if_neg hs]
    split_ifs
    · exact mul_nonneg
        (mul_nonneg (full_active_edge_skeleton_abs_mass_nonneg _ _ _ _ _ _ _ _ _ _ _) (pow_nonneg hv _))
        (prod_nonneg fun g _ => mul_nonneg (pow_nonneg (hη g) _)
          (pow_nonneg (sum_nonneg fun p _ => hμ g p) _))
    · exact le_rfl
end Edge
end Bounty
end
section
open Finset Filter
namespace Bounty
end Bounty
end
section
open Finset Classical
namespace Bounty
section Mixed
variable {I K S : Type} [Fintype S] {N J ell B : ℕ}
  {Ps : S → Finset ℕ} {P : Fin N → Finset ℕ}
  [∀ g (p : P g), NeZero p.val]
  (C : Fin N → Finset (Fin J)) (k : ℤ)
  (steps : List (Option (I ⊕ K)))
  (code : BirthForestCode
    (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin N => J + ell) B steps)))
  (θ : (Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin N => J + ell) B steps)) ×
    Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin N => J + ell) B steps))) → ℝ)
  (encode : ((g : Fin N) × P g) → ℤ)
  (i : Fin steps.length) (tag : K) (hi : steps.get i = some (.inr tag))
end Mixed
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_whole_pair_comparison {G : Type*} [Fintype G] [dG : DecidableEq G]
    (P : G → Finset ℕ) {J ell : ℕ} (C : G → Finset (Fin J))
    (hprime : ∀ g p, p ∈ P g → p.Prime)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (V : G → ℝ) (hV : ∀ g, 0 < V g)
    (hMass : ∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g)
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1)
    (aux : PhysicalAuxLabels P C) {w z : ℕ} (hw : 0 < w) (hz : 0 < z)
    {Pmin : ℝ} (hPmin : 0 < Pmin) (hp : ∀ g (p : P g), Pmin ≤ (p.val : ℝ))
    (K : PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → ℂ)
    (b : GroupMarkedLists P (fun g => ell + (C g).card) →
      GroupMarkedLists P (fun g => ell + (C g).card) → ℂ)
    {H : ℝ} (hH : 0 ≤ H)
    (hK : ∀ L R, physicalSharedCompatible C L R → ‖K L R‖ ≤ H)
    (hb : ∀ (u : GroupMarkedListsAt P (fun g => ell + (C g).card) (w : ℤ))
      (v : GroupMarkedListsAt P (fun g => ell + (C g).card) (z : ℤ)), ‖b u.val v.val‖ ≤ H)
    (hgood : ∀ L R, physicalSharedCompatible C L R →
      (∀ g j, physicalSharedAux C L g j ∉ physicalSharedForbidden C aux g w z) →
      K L R = b (physicalGroupUnsharedEmbedding C L) (physicalGroupUnsharedEmbedding C R)) :
    ‖physicalFullPairCorrelation P C V q w z K -
      (markedDivisorWeight univ P q V (fun g => ell + (C g).card) (w : ℤ) : ℂ) *
      (markedDivisorWeight univ P q V (fun g => ell + (C g).card) (z : ℤ) : ℂ) *
      groupMarkedAverage P (fun g => ell + (C g).card) (w : ℤ) (fun u =>
        groupMarkedAverage P (fun g => ell + (C g).card) (z : ℤ) (b u))‖ ≤
      (markedDivisorWeight univ P q V (fun g => ell + (C g).card) (w : ℤ) *
        markedDivisorWeight univ P q V (fun g => ell + (C g).card) (z : ℤ)) *
      ((∑ g, (J - (C g).card : ℕ) *
          (Real.log w / Real.log 2 + Real.log z / Real.log 2 + J) / (V g * Pmin)) *
        (H + H / q ^ (2 * ∑ g : G, (J - (C g).card)))) := by
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  let W0 := markedDivisorWeight univ P q V (fun g => ell + (C g).card) (w : ℤ)
  let W1 := markedDivisorWeight univ P q V (fun g => ell + (C g).card) (z : ℤ)
  let δ : ℝ := ∑ g, (J - (C g).card : ℕ) *
    (Real.log w / Real.log 2 + Real.log z / Real.log 2 + J) / (V g * Pmin)
  let T : ℂ := (W0 : ℂ) * (W1 : ℂ) *
    groupMarkedAverage P (fun g => ell + (C g).card) (w : ℤ) (fun u =>
      groupMarkedAverage P (fun g => ell + (C g).card) (z : ℤ) (b u))
  let Kg : PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → ℂ := fun L R =>
    if ∀ g j, physicalSharedAux C L g j ∉ physicalSharedForbidden C aux g w z then K L R else 0
  let Kb : PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → ℂ := fun L R =>
    if ¬(∀ g j, physicalSharedAux C L g j ∉ physicalSharedForbidden C aux g w z) then K L R else 0
  have hsplit : physicalFullPairCorrelation P C V q w z K =
      physicalFullPairCorrelation P C V q w z Kg + physicalFullPairCorrelation P C V q w z Kb := by
    rw [← physical_full_pair_add]
    apply physical_full_pair_congr
    intro L R _
    dsimp only [Kg, Kb]
    by_cases ha : ∀ g j, physicalSharedAux C L g j ∉ physicalSharedForbidden C aux g w z
    · simp only [if_pos ha, if_neg (not_not.mpr ha), add_zero]
    · simp only [if_neg ha, if_pos ha, zero_add]
  have hg : ‖physicalFullPairCorrelation P C V q w z Kg - T‖ ≤ (W0 * W1) * (δ * H) := by
    have he : physicalFullPairCorrelation P C V q w z Kg =
        physicalFullPairCorrelation P C V q w z (fun L R =>
          if ∀ g j, physicalSharedAux C L g j ∉ physicalSharedForbidden C aux g w z then
            b (physicalGroupUnsharedEmbedding C L) (physicalGroupUnsharedEmbedding C R) else 0) := by
      apply physical_full_pair_congr
      intro L R hLR
      dsimp only [Kg]
      by_cases ha : ∀ g j, physicalSharedAux C L g j ∉ physicalSharedForbidden C aux g w z
      · rw [if_pos ha, if_pos ha, hgood L R hLR ha]
      · rw [if_neg ha, if_neg ha]
    rw [he]
    exact physical_good_pair_comparison P C hprime hdis V hV hMass hq0.le aux hw hz hPmin hp b hH hb
  have hbad : ‖physicalFullPairCorrelation P C V q w z Kb‖ ≤
      (W0 * W1) * (δ * (H / q ^ (2 * ∑ g : G, (J - (C g).card)))) := by
    simpa only [physicalFullPairCorrelation, Kb, mul_ite, mul_zero] using
      physical_bad_original_pair_norm_le P C hprime hdis V hV hMass hq0 hq1
        aux hw hz hPmin hp K hH hK
  change ‖physicalFullPairCorrelation P C V q w z K - T‖ ≤
    (W0 * W1) * (δ * (H + H / q ^ (2 * ∑ g : G, (J - (C g).card))))
  calc
    _ = ‖(physicalFullPairCorrelation P C V q w z Kg - T) +
        physicalFullPairCorrelation P C V q w z Kb‖ := by
      rw [hsplit]
      congr 1
      ring
    _ ≤ ‖physicalFullPairCorrelation P C V q w z Kg - T‖ +
        ‖physicalFullPairCorrelation P C V q w z Kb‖ := norm_add_le _ _
    _ ≤ (W0 * W1) * (δ * H) +
        (W0 * W1) * (δ * (H / q ^ (2 * ∑ g : G, (J - (C g).card)))) := add_le_add hg hbad
    _ = _ := by ring
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Coefficient
variable {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
  (P : G → Finset ℕ) (V : G → ℝ) (probes : G → Finset (Fin J))
  (r t : Finset G) (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ)
  (i : RepeatedBigPrimePatternIndex (ell := ell) probes r t)
  (aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t i))
  (a b : ℝ) (w z : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalOriginalPrimePairCoefficient
    (L R : PhysicalMarkLists P J ell) : ℂ :=
  let C := repeatedBigPrimePatternCut probes r t i
  let kept := fun U : Finset (RepeatedBigFlatIndex G J ell) =>
    primeProductRetainedCells (fun j : U => P j.val.1) (fun j => V j.val.1) h ξ
  if physicalListAdmissible C aux L R then
    (repeatedBigPrimePatternWeight probes r t i *
      repeatedBigPrimePatternKernel P V probes r t hrt Q h kept i
        (fun g s => L g s) (fun g s => R g s) aux) *
      physicalPhase a (physicalSharedFactor C L * w) *
      physicalPhase b (physicalSharedFactor C L * z) *
      physicalPhase (-(a+b)) (physicalD C L aux)
  else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalUnsharedPrimePairCoefficient
    (u v : GroupMarkedLists P (fun g => ell + (repeatedBigPrimePatternCut probes r t i g).card)) : ℂ :=
  let C := repeatedBigPrimePatternCut probes r t i
  let kept := fun U : Finset (RepeatedBigFlatIndex G J ell) =>
    primeProductRetainedCells (fun j : U => P j.val.1) (fun j => V j.val.1) h ξ
  if physicalUnsharedAuxAvoids C aux u ∧ physicalUnsharedAuxAvoids C aux v then
    (repeatedBigPrimePatternWeight probes r t i *
      physicalUnsharedPrimePatternKernel P V probes r t hrt Q h kept i u v aux) *
      physicalPhase a w * physicalPhase b z * physicalPhase (-(a+b)) (physicalFreeFactor C aux)
  else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_original_prime_pair_coefficient_norm_le (hξ : 0 < ξ)
    (L R : PhysicalMarkLists P J ell) :
    ‖physicalOriginalPrimePairCoefficient P V probes r t hrt Q h ξ i aux a b w z L R‖ ≤
      repeatedBigPrimePatternBound probes r t Q ξ i := by
  unfold physicalOriginalPrimePairCoefficient
  dsimp only
  split_ifs
  · rw [physical_prime_pattern_kernel_factors_unshared]
    simpa only [norm_mul, physical_phase_norm, mul_one] using
      physical_unshared_weighted_prime_pattern_norm_le P V probes r t hrt Q h ξ hξ i
        (physicalGroupUnsharedEmbedding (repeatedBigPrimePatternCut probes r t i) L)
        (physicalGroupUnsharedEmbedding (repeatedBigPrimePatternCut probes r t i) R) aux
  · simpa only [norm_zero] using repeated_big_prime_pattern_bound_nonneg probes r t Q ξ i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_unshared_prime_pair_coefficient_norm_le (hξ : 0 < ξ)
    (u v : GroupMarkedLists P (fun g => ell + (repeatedBigPrimePatternCut probes r t i g).card)) :
    ‖physicalUnsharedPrimePairCoefficient P V probes r t hrt Q h ξ i aux a b w z u v‖ ≤
      repeatedBigPrimePatternBound probes r t Q ξ i := by
  unfold physicalUnsharedPrimePairCoefficient
  dsimp only
  split_ifs
  · exact physical_unshared_prime_three_phase_norm_le P V probes r t hrt Q h ξ hξ
      i u v aux a b (-(a+b)) w z _
  · simpa only [norm_zero] using repeated_big_prime_pattern_bound_nonneg probes r t Q ξ i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_prime_pair_coefficient_eq_of_good_shared
    (hprime : ∀ g p, p ∈ P g → p.Prime) (hw : 0 < w) (hz : 0 < z)
    (L R : PhysicalMarkLists P J ell)
    (hLR : physicalSharedCompatible (repeatedBigPrimePatternCut probes r t i) L R)
    (hgood : ∀ g j, physicalSharedAux (repeatedBigPrimePatternCut probes r t i) L g j ∉
      physicalSharedForbidden (repeatedBigPrimePatternCut probes r t i) aux g w z) :
    physicalOriginalPrimePairCoefficient P V probes r t hrt Q h ξ i aux a b w z L R =
      physicalUnsharedPrimePairCoefficient P V probes r t hrt Q h ξ i aux a b w z
        (physicalGroupUnsharedEmbedding (repeatedBigPrimePatternCut probes r t i) L)
        (physicalGroupUnsharedEmbedding (repeatedBigPrimePatternCut probes r t i) R) := by
  unfold physicalOriginalPrimePairCoefficient physicalUnsharedPrimePairCoefficient
  dsimp only
  rw [physical_list_admissible_iff_of_good_shared _ aux L R w z hLR hgood]
  split_ifs
  · rw [physical_prime_pattern_kernel_factors_unshared, physical_D_shared_free]
    have hd : 0 < physicalFreeFactor (repeatedBigPrimePatternCut probes r t i) aux :=
      prod_pos (fun g _ => prod_pos (fun j _ => (hprime g _ (aux g j).property).pos))
    have he := physical_shared_phase_cancel a b
      (physical_shared_factor_pos (repeatedBigPrimePatternCut probes r t i) L hprime) hw hz hd
    simp only [mul_assoc] at he ⊢
    rw [he]
  · rfl
end Coefficient
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_fixed_root_full_pair_of_coverage
    {G : Type*} [Fintype G] [DecidableEq G] {P : G → Finset ℕ} {J ell : ℕ}
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (hprime : ∀ g p, p ∈ P g → p.Prime)
    (V : G → ℝ) (C : G → Finset (Fin J)) (q a b : ℝ) (k : ℤ)
    (K : PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P C → ℂ)
    (aux : PhysicalAuxLabels P C) (positions W : Finset ℤ)
    (hW : ∀ L : PhysicalMarkLists P J ell, ∀ n ∈ positions,
      n / physicalSharedFactor C L ∈ W)
    (f g : ℤ → ℂ) (Ψ : ℝ → ℂ) (Z : ℝ)
    (hf : ∀ (L : PhysicalMarkLists P J ell) w,
      f ((physicalSharedFactor C L : ℤ) * w) = f w)
    (hg : ∀ (L : PhysicalMarkLists P J ell) w,
      g ((physicalSharedFactor C L : ℤ) * w) = g w)
    (hcover : ∀ w ∈ W,
      Ψ ((w : ℝ) / (Z * physicalFreeFactor C aux)) * (w : ℂ)⁻¹ *
        (starRingEnd ℂ) (f w) * g (w + k * (physicalFreeFactor C aux : ℕ)) ≠ 0 →
      ∀ L : PhysicalMarkLists P J ell,
        (physicalSharedFactor C L : ℤ) * w ∈ positions ∧
        (physicalSharedFactor C L : ℤ) *
          (w + k * (physicalFreeFactor C aux : ℕ)) ∈ positions) :
    physicalFixedRootCorrelation V C q (-(a+b)) k K aux positions
      (fun n => physicalPhase (-a) n.natAbs * f n)
      (fun n => physicalPhase b n.natAbs * g n) Ψ Z =
    (physicalAuxMass V C aux : ℂ) * ∑ w ∈ W,
      (Ψ ((w : ℝ) / (Z * physicalFreeFactor C aux)) * (w : ℂ)⁻¹ *
        (starRingEnd ℂ) (f w) * g (w + k * (physicalFreeFactor C aux : ℕ))) *
      physicalFullPairCorrelation P C V q w.natAbs
        (w + k * (physicalFreeFactor C aux : ℕ)).natAbs
        (physicalPhasedPairCoefficient C K aux a b w.natAbs
          (w + k * (physicalFreeFactor C aux : ℕ)).natAbs) := by
  rw [physical_fixed_root_full_pair_guarded hdis hprime V C q a b k K aux positions W hW
    f g Ψ Z hf hg]
  apply congrArg (fun z : ℂ => (physicalAuxMass V C aux : ℂ) * z)
  apply sum_congr rfl
  intro w hw
  by_cases ht : Ψ ((w : ℝ) / (Z * physicalFreeFactor C aux)) * (w : ℂ)⁻¹ *
      (starRingEnd ℂ) (f w) * g (w + k * (physicalFreeFactor C aux : ℕ)) = 0
  · rw [ht, zero_mul, zero_mul]
  · apply congrArg (fun z : ℂ =>
      (Ψ ((w : ℝ) / (Z * physicalFreeFactor C aux)) * (w : ℂ)⁻¹ *
        (starRingEnd ℂ) (f w) * g (w + k * (physicalFreeFactor C aux : ℕ))) * z)
    apply physical_full_pair_congr
    intro L R _
    exact if_pos (hcover w hw ht L)
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_unshared_aux_avoids_of_no_free_divisor {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (C : G → Finset (Fin J)) (aux : PhysicalAuxLabels P C)
    (n : ℤ) (hn : ∀ p ∈ physicalFreePrimeSet C aux, ¬ (p : ℤ) ∣ n)
    (u : GroupMarkedListsAt P (fun g => ell + (C g).card) n) :
    physicalUnsharedAuxAvoids C aux u.val := by
  intro g j s he
  have hp : (aux g j).val ∈ physicalFreePrimeSet C aux :=
    (physical_mem_free_prime_set C aux _).mpr ⟨g, j, rfl⟩
  have hd := u.property g s
  rw [← he] at hd
  exact hn _ hp hd
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_no_free_divisor_shift {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J : ℕ} (C : G → Finset (Fin J)) (aux : PhysicalAuxLabels P C)
    (n k : ℤ) (hn : ∀ p ∈ physicalFreePrimeSet C aux, ¬ (p : ℤ) ∣ n) :
    ∀ p ∈ physicalFreePrimeSet C aux, ¬ (p : ℤ) ∣ n + k * (physicalFreeFactor C aux : ℕ) := by
  intro p hp hz
  apply hn p hp
  simpa only [add_sub_cancel_right] using dvd_sub hz (physical_free_prime_set_dvd_step C aux k hp)
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_free_prime_set_supported {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J : ℕ} (C : G → Finset (Fin J)) (aux : PhysicalAuxLabels P C)
    (hprime : ∀ g p, p ∈ P g → p.Prime) (Q : Finset ℕ) (hQ : ∀ g, P g ⊆ Q)
    {p : ℕ} (hp : p ∈ physicalFreePrimeSet C aux) : p ∈ Nat.factoredNumbers Q := by
  obtain ⟨g, j, rfl⟩ := (physical_mem_free_prime_set C aux p).mp hp
  have h := hprime g _ (aux g j).property
  apply Nat.mem_factoredNumbers_of_primeFactors_subset h.ne_zero
  rw [h.primeFactors]
  exact singleton_subset_iff.mpr (hQ g (aux g j).property)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_free_prime_set_lower {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J : ℕ} (C : G → Finset (Fin J)) (aux : PhysicalAuxLabels P C)
    {Pmin : ℝ} (hP : ∀ g (p : P g), Pmin ≤ (p.val : ℝ))
    {p : ℕ} (hp : p ∈ physicalFreePrimeSet C aux) : Pmin ≤ (p : ℝ) := by
  obtain ⟨g, j, rfl⟩ := (physical_mem_free_prime_set C aux p).mp hp
  exact hP g (aux g j)
end Bounty
end
section
open Finset Real
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_pattern_absolute_error {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ)
    (hV : ∀ g, 0 < V g) (hMass : ∀ g, ∑ p ∈ P g, 1/(p : ℝ) = V g)
    (probes : G → Finset (Fin J)) (r t : Finset G) {B : ℝ}
    (F : ∀ i : RepeatedBigPrimePatternIndex (ell := ell) probes r t,
      PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t i) → ℂ)
    (hF : ∀ i aux, ‖F i aux‖ ≤ B) :
    ‖∑ i : RepeatedBigPrimePatternIndex (ell := ell) probes r t,
      ∑ aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t i),
        (physicalAuxMass V (repeatedBigPrimePatternCut probes r t i) aux : ℂ)*F i aux‖ ≤
      (Fintype.card (RepeatedBigPrimePatternIndex (ell := ell) probes r t) : ℝ)*B := by
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _i : RepeatedBigPrimePatternIndex (ell := ell) probes r t, B := by
      apply sum_le_sum
      intro i _
      exact physical_auxiliary_error_average V _ hV hMass (F i) (hF i)
    _ = _ := by simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_pattern_error_power {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ)
    (hV : ∀ g, 0 < V g) (hMass : ∀ g, ∑ p ∈ P g, 1/(p : ℝ) = V g)
    (probes : G → Finset (Fin J)) (r t : Finset G) {L A D : ℝ} (hL : 0 < L)
    (hcard : (Fintype.card (RepeatedBigPrimePatternIndex (ell := ell) probes r t) : ℝ) ≤ L^A)
    (F : ∀ i : RepeatedBigPrimePatternIndex (ell := ell) probes r t,
      PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t i) → ℂ)
    (hF : ∀ i aux, ‖F i aux‖ ≤ L^(-(D+A))) :
    ‖∑ i : RepeatedBigPrimePatternIndex (ell := ell) probes r t,
      ∑ aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t i),
        (physicalAuxMass V (repeatedBigPrimePatternCut probes r t i) aux : ℂ)*F i aux‖ ≤ L^(-D) := by
  apply (physical_pattern_absolute_error V hV hMass probes r t F hF).trans
  calc
    _ ≤ L^A*L^(-(D+A)) := mul_le_mul_of_nonneg_right hcard (rpow_nonneg hL.le _)
    _ = _ := by rw [← rpow_add hL]; congr 1; ring
end Bounty
end
section
open Filter Finset Set MeasureTheory
namespace Bounty
end Bounty
end
end
