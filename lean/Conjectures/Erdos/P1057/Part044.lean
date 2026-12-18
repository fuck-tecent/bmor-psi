import Conjectures.Erdos.P1057.Part043

universe u uA uE uF uG uJ uK uP uX uY v w z

section
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cleanFullMemoryEventAction {S G : Type*}
    [Fintype S] [Fintype G] [dG : DecidableEq G]
    {Ps : S → Finset ℕ} {P : G → Finset ℕ} {J ell B : ℕ}
    [∀ g (p : P g), NeZero p.val]
    (V : G → ℝ) (b : ∀ g, P g → ℝ) (C : G → Finset (Fin J))
    (ζ θ ρ : ℝ) (k : ℤ)
    (D : SharedActiveLabels (fun g => ↥(P g)) (cleanFullSharedSlots (ell := ell) C) →
      PhysicalAuxLabels P C → G → ℤ)
    (K : RepeatedBigLists P J ell → RepeatedBigLists P J ell → PhysicalAuxLabels P C → ℂ)
    (d : PhysicalSharedLists Ps J)
    (f : CleanFullMemoryState P J ell B → PhysicalResidues Ps → ℂ)
    (x : CleanFullMemoryState P J ell B) (rs : PhysicalResidues Ps) : ℂ :=
  let source := (cleanFullMemoryEquiv P J ell B x).2.2.1
  let c := (productActiveMemorySplit (cleanFullSharedSlots C) B x).1
  let s := (productActiveMemorySplit (cleanFullSharedSlots C) B x).2
  let δ := fun c aux (_ : G) => -cleanFullSharedStep k C c aux d
  let Ψ := fun c aux (fresh : ∀ g, Fin (cleanFullSharedSlots (ell := ell) C g)ᶜ.card → P g) =>
    if repeatedBigAuxAvoids C aux source ∧
        repeatedBigAuxAvoids C aux (repeatedBigFill C source (cleanFullFreshEquiv P C fresh)) then
      K source (repeatedBigFill C source (cleanFullFreshEquiv P C fresh)) aux *
        physicalPhase ζ (cleanFullSharedD C c aux) *
        physicalReturnPhase θ (cleanFullSharedStep k C c aux d) *
        physicalPhase ζ (physicalSharedProduct d) else 0
  ∑ e : FullActiveEdgeEvent (fun g (q : P g) => q.val) (cleanFullSharedSlots C) B
      (fun _ => PhysicalAuxLabels P C) δ D x,
    (fullActiveEdgeEventWeight (fun g (q : P g) => q.val) (cleanFullSharedSlots C) B
      (fun _ => PhysicalAuxLabels P C) δ D (fun _ aux => physicalAuxMass V C aux)
      (fun g => tiltedPhysicalBirthLaw V g (b g)) ρ V x e : ℂ) *
    (if ∀ g, (e.2 g).1 = ∅ ∧ (e.2 g).2.1 = ∅ then
      Ψ c e.1 (fun g => (unrestrictedJointEventTarget (fun g (q : P g) => q.val)
        (δ c e.1) (D c e.1) (fun g => (cleanFullSharedSlots C g)ᶜ.card) B s e.2 g).1)
      else 0) *
    f (fullActiveEdgeEventTarget (fun g (q : P g) => q.val) (cleanFullSharedSlots C) B
      (fun _ => PhysicalAuxLabels P C) δ D x e)
      (physicalTranslateResidues rs (cleanFullSharedStep k C c e.1 d))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_full_memory_event_action_apply {S G : Type*}
    [Fintype S] [Fintype G] [dG : DecidableEq G]
    {Ps : S → Finset ℕ} {P : G → Finset ℕ} {J ell B : ℕ}
    [∀ g (p : P g), NeZero p.val]
    (V : G → ℝ) (b : ∀ g, P g → ℝ) (C : G → Finset (Fin J))
    (ζ θ ρ : ℝ) (k : ℤ)
    (D : SharedActiveLabels (fun g => ↥(P g)) (cleanFullSharedSlots (ell := ell) C) →
      PhysicalAuxLabels P C → G → ℤ)
    (K : RepeatedBigLists P J ell → RepeatedBigLists P J ell → PhysicalAuxLabels P C → ℂ)
    (d : PhysicalSharedLists Ps J)
    (f : CleanFullMemoryState P J ell B → PhysicalResidues Ps → ℂ)
    (hf : ∀ r, ProductMemorySymmetric (fun x => f x r))
    (N : G → Fin (B + 1)) (p : FixedOrderedMemoryLabels P (fun g => (N g).val))
    (source : RepeatedBigLists P J ell) (rm : FixedOrderedResidues p) (rs : PhysicalResidues Ps) :
    cleanFullMemoryEventAction V b C ζ θ ρ k D K d f (cleanFullMemoryState N p source rm) rs =
      if (∑ g, (N g).val) ≤ B then
        ∑ aux : PhysicalAuxLabels P C, ∑ target : RepeatedBigLists P J ell,
          (cleanHybridBetweenKernel V b C ζ θ ρ k (fun _ => B) p rm K d aux source target *
            physicalPhase ζ (physicalSharedProduct d)) *
          f (cleanFullMemoryState N p target
            (fixedOrderedResidueTranslate p rm (cleanHybridStep k C source aux d)))
            (physicalTranslateResidues rs (cleanHybridStep k C source aux d))
      else 0 := by
  have hc : cleanFullMemoryEquiv P J ell B (cleanFullMemoryState N p source rm) =
      ⟨N, p, source, rm⟩ :=
    (cleanFullMemoryEquiv P J ell B).apply_symm_apply ⟨N, p, source, rm⟩
  unfold cleanFullMemoryEventAction
  rw [hc]
  exact (by
    cases Subsingleton.elim dG (Classical.typeDecidableEq G)
    let x := cleanFullMemoryState N p source rm
    let c := (productActiveMemorySplit (cleanFullSharedSlots C) B x).1
    let s := (productActiveMemorySplit (cleanFullSharedSlots C) B x).2
    let δ := fun c aux (_ : G) => -cleanFullSharedStep (P := P) (ell := ell) k C c aux d
    let Ψ := fun c aux (fresh : ∀ g, Fin (cleanFullSharedSlots (ell := ell) C g)ᶜ.card → P g) =>
      if repeatedBigAuxAvoids C aux source ∧
          repeatedBigAuxAvoids C aux (repeatedBigFill C source (cleanFullFreshEquiv P C fresh)) then
        K source (repeatedBigFill C source (cleanFullFreshEquiv P C fresh)) aux *
          physicalPhase ζ (cleanFullSharedD (P := P) (ell := ell) C c aux) *
          physicalReturnPhase θ (cleanFullSharedStep (P := P) (ell := ell) k C c aux d) *
          physicalPhase ζ (physicalSharedProduct d) else 0
    have h := full_active_clean_event_sum (fun g (q : P g) => q.val)
      (cleanFullSharedSlots C) B (fun _ => PhysicalAuxLabels P C) δ D
      (fun _ aux => physicalAuxMass V C aux) (fun g => tiltedPhysicalBirthLaw V g (b g)) ρ V Ψ
      (fun c aux x => f x (physicalTranslateResidues rs (cleanFullSharedStep k C c aux d)))
      (fun c aux => hf _) x
    dsimp only at h
    refine h.trans ?_
    rw [show productTotalMemory x = ∑ g, (N g).val from
      cleanFullMemoryState_total_memory N p source rm]
    split_ifs
    · apply sum_congr rfl
      intro aux _
      dsimp only [δ, Ψ, c, s, x]
      simp only [cleanFullSharedD_split, cleanFullSharedStep_split]
      exact clean_full_memory_fresh_kernel_row V b C ζ θ ρ k N p rm d K aux source
        (fun x => f x (physicalTranslateResidues rs (cleanHybridStep k C source aux d)))
    · rfl
  )
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cleanFullMemoryPatternEventAction {I S G : Type*}
    [Fintype I] [Fintype S] [Fintype G] [dG : DecidableEq G]
    {Ps : S → Finset ℕ} {P : G → Finset ℕ} {J ell B : ℕ}
    [∀ g (p : P g), NeZero p.val]
    (V : G → ℝ) (b : ∀ g, P g → ℝ) (C : I → G → Finset (Fin J))
    (ζ θ ρ : ℝ) (k : ℤ)
    (D : ∀ i, SharedActiveLabels (fun g => ↥(P g)) (cleanFullSharedSlots (ell := ell) (C i)) →
      PhysicalAuxLabels P (C i) → G → ℤ)
    (K : ∀ i, RepeatedBigLists P J ell → RepeatedBigLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (d : PhysicalSharedLists Ps J)
    (f : CleanFullMemoryState P J ell B → PhysicalResidues Ps → ℂ)
    (x : CleanFullMemoryState P J ell B) (rs : PhysicalResidues Ps) : ℂ :=
  ∑ i, cleanFullMemoryEventAction V b (C i) ζ θ ρ k (D i) (K i) d f x rs
section
variable
  {I S G : Type*}
  [sharedInstance1 : Fintype I]
  [sharedInstance2 : Fintype S]
  [sharedInstance3 : Fintype G]
  [dG : DecidableEq G]
  {Ps : S → Finset ℕ}
  {P : G → Finset ℕ}
  {J ell B : ℕ}
  [sharedInstance8 : ∀ g (p : P g), NeZero p.val]
  (V : G → ℝ)
  (b : ∀ g, P g → ℝ)
  (C : I → G → Finset (Fin J))
  (ζ θ ρ : ℝ)
  (k : ℤ)
  (D : ∀ i, SharedActiveLabels (fun g => ↥(P g)) (cleanFullSharedSlots (ell := ell) (C i)) →
      PhysicalAuxLabels P (C i) → G → ℤ)
  (K : ∀ i, RepeatedBigLists P J ell → RepeatedBigLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
  (d : PhysicalSharedLists Ps J)
  (f : CleanFullMemoryState P J ell B → PhysicalResidues Ps → ℂ)
  (hf : ∀ r, ProductMemorySymmetric (fun x => f x r))
include I S G sharedInstance1 sharedInstance2 sharedInstance3 dG Ps P J ell B sharedInstance8 V b C ζ θ ρ k D K d f hf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_full_memory_pattern_event_action  :
    cleanFullMemoryPatternEventAction V b C ζ θ ρ k D K d f =
      cleanFullMemoryCutoff (cleanFullMemoryPatternDampedAction V b C ζ θ ρ k K d f) := by
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  apply clean_full_memory_slice_ext
  intro N p
  funext source r
  change (∑ i, cleanFullMemoryEventAction V b (C i) ζ θ ρ k (D i) (K i) d f
      (cleanFullMemoryState N p source r.2) r.1) = _
  change _ = if productTotalMemory (cleanFullMemoryState N p source r.2) ≤ B then
    cleanFullMemoryPatternDampedAction V b C ζ θ ρ k K d f
      (cleanFullMemoryState N p source r.2) r.1 else 0
  rw [cleanFullMemoryState_total_memory, clean_full_memory_pattern_damped_apply]
  by_cases h : (∑ g, (N g).val) ≤ B
  · rw [if_pos h]
    apply sum_congr rfl
    intro i _
    have hi := clean_full_memory_event_action_apply V b (C i) ζ θ ρ k (D i) (K i)
      d f hf N p source r.2 r.1
    simp only [if_pos h] at hi
    convert hi using 1
    · congr 1
    · apply sum_congr
      · exact congrArg (fun i : Fintype _ => @Finset.univ _ i) (Subsingleton.elim _ _)
      · intro aux _
        apply sum_congr
        · exact congrArg (fun i : Fintype _ => @Finset.univ _ i) (Subsingleton.elim _ _)
        · intro target _
          rfl
  · rw [if_neg h]
    apply sum_eq_zero
    intro i _
    have hi := clean_full_memory_event_action_apply V b (C i) ζ θ ρ k (D i) (K i)
      d f hf N p source r.2 r.1
    simp only [if_neg h] at hi
    convert hi using 1
    congr 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_full_memory_projected_event_action  :
    cleanFullMemoryActiveMap (cleanFullMemoryPatternEventAction V b C ζ θ ρ k D K d
      (cleanFullMemoryActiveMap f)) =
      cleanFullMemoryCutoff (cleanFullMemoryActiveMap (cleanFullMemoryPatternDampedAction
        V b C ζ θ ρ k K d (cleanFullMemoryActiveMap (cleanFullMemoryCutoff f)))) := by
  have hsym : ∀ r, ProductMemorySymmetric (fun x => cleanFullMemoryActiveMap f x r) :=
    fun r => fullActiveAverage_symmetric (fun x => f x r) (hf r)
  rw [clean_full_memory_pattern_event_action V b C ζ θ ρ k D K d _ hsym,
    ← clean_full_memory_cutoff_active_map,
    clean_full_memory_double_cutoff_projected_damped_action]
end
end Bounty
end
section
open Finset Classical
namespace Bounty
section Paths
variable {J K G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Type*} [∀ g, Fintype (P g)]
    (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)] {M : G → ℕ}
    (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*) [∀ k c, Fintype (A k c)]
    (Δ D : ∀ k c, A k c → G → ℤ) (ω : ∀ k c, A k c → ℝ)
    (μ : ∀ g, P g → ℝ) (q : J → ℝ) (ρ : ℝ) (V : G → ℝ)
    (steps : List (Option (J ⊕ K)))
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
end Paths
end Bounty
end
section
open Finset Classical
namespace Bounty
section Mass
variable {J K G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Type*} [∀ g, Fintype (P g)]
    (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)] {M : G → ℕ}
    (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*) [∀ k c, Fintype (A k c)]
    (Δ D : ∀ k c, A k c → G → ℤ) (ω : ∀ k c, A k c → ℝ)
    (μ : ∀ g, P g → ℝ) (q : J → ℝ) (ρ : ℝ) (V : G → ℝ)
end Mass
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedLengthRowFactor {J K G : Type*} [Fintype G]
    {P : G → Type*} [∀ g, Fintype (P g)]
    (μ : ∀ g, P g → ℝ) (q : J → ℝ) (ρ v vmin : ℝ) (V : G → ℝ) (T : ℕ) :
    Option (J ⊕ K) → ℝ
  | none => 1
  | some (.inl j) => ∏ g, Real.exp ((|(1 - q j) * V g / ρ| * ∑ p, μ g p) * v)
  | some (.inr _) => unrestrictedEdgeRowBound ρ v vmin T ^ Fintype.card G
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fullMixedLengthRowFactor_nonneg {J K G : Type*} [Fintype G]
    {P : G → Type*} [∀ g, Fintype (P g)]
    (μ : ∀ g, P g → ℝ) (q : J → ℝ) (ρ v vmin : ℝ) (V : G → ℝ) (T : ℕ)
    (hρ : ρ < 1) (hv : 0 ≤ v) (tag : Option (J ⊕ K)) :
    0 ≤ fullMixedLengthRowFactor μ q ρ v vmin V T tag := by
  cases tag with
  | none => exact zero_le_one
  | some tag =>
    cases tag with
    | inl j => exact prod_nonneg fun _ _ => (Real.exp_pos _).le
    | inr k => exact pow_nonneg (unrestricted_edge_row_bound_nonneg hρ hv T) _
section Mixed
variable {J K G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Type*} [∀ g, Fintype (P g)]
    (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)] {M : G → ℕ}
    (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*) [∀ k c, Fintype (A k c)]
    (Δ D : ∀ k c, A k c → G → ℤ) (ω : ∀ k c, A k c → ℝ)
    (μ : ∀ g, P g → ℝ) (q : J → ℝ) (ρ v vmin : ℝ) (V : G → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_permutation_mixed_length_row_le
    (hω : ∀ k c a, 0 ≤ ω k c a) (hωmass : ∀ k c, ∑ a, ω k c a ≤ 1)
    (hμ : ∀ g p, 0 ≤ μ g p) (hmass : ∀ g, ∑ p, μ g p ≤ 2)
    (hq0 : ∀ j, 0 ≤ q j) (hq1 : ∀ j, q j ≤ 1)
    (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hv : 1 < v) (hvmin : 0 < vmin)
    (hV : ∀ g, vmin ≤ V g)
    (hD : ∀ j, q j / ρ ^ 2 + ((1 - q j) / ρ) / v ≤ 1)
    (T : ℕ) (ht : ∀ k g, (S k g)ᶜ.card ≤ T)
    (tag : Option (J ⊕ K))
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) :
    let _ : ∀ (tag : Option (J ⊕ K)) s, Fintype (FullPermutationMixedEvent n S B A Δ D tag s) :=
      fullPermutationMixedEventFintype n S B A Δ D
    (∑ e : FullPermutationMixedEvent n S B A Δ D tag s,
      |fullPermutationMixedEventWeight n S B A Δ D ω μ q ρ V tag s e| *
        productLengthLyapunov v (fullPermutationMixedEventTarget n S B A Δ D tag s e)) ≤
      fullMixedLengthRowFactor μ q ρ v vmin V T tag * productLengthLyapunov v s := by
  let _ : ∀ (tag : Option (J ⊕ K)) s, Fintype (FullPermutationMixedEvent n S B A Δ D tag s) :=
    fullPermutationMixedEventFintype n S B A Δ D
  cases tag with
  | none =>
    have hm : (∑ e : FullPermutationMixedEvent (J := J) n S B A Δ D none s,
        fullActivePermutationWeight M e.down) = 1 :=
      ((Equiv.ulift : FullPermutationMixedEvent (J := J) n S B A Δ D none s ≃
        FullActiveSlotPermutations M).sum_comp (fullActivePermutationWeight M)).trans
          (fullActivePermutationWeight_mass M)
    change (∑ e : FullPermutationMixedEvent (J := J) n S B A Δ D none s,
      |fullActivePermutationWeight M e.down| * productLengthLyapunov v s) ≤ 1 * productLengthLyapunov v s
    simp_rw [abs_of_nonneg (fullActivePermutationWeight_nonneg M _)]
    rw [← sum_mul, hm]
  | some tag =>
    cases tag with
    | inl j =>
      have he := (Equiv.ulift : FullPermutationMixedEvent n S B A Δ D (some (.inl j)) s ≃
        CoupledGhostEvent M B s).sum_comp (fun e =>
          |coupledGhostJointEventWeight (fun g => physicalGhostRetention (n g) (q j) ρ)
            (fun g => physicalGhostTermination (n g) (q j) ρ)
            (fun g => physicalGhostBirth (n g) (q j) ρ (V g))
            (fun g => unrestrictedResidueWeight (μ g)) M B s e| *
            productLengthLyapunov v (coupledGhostJointEventTarget M B s e))
      apply le_trans ?_ (coupled_physical_ghost_length_row_le n μ (q j) ρ v V hμ (hq0 j) (hq1 j)
        hρ0 (zero_lt_one.trans hv) (hD j) M B s)
      apply le_of_eq
      refine Eq.trans ?_ he
      apply sum_congr
      · exact congrArg (fun i : Fintype _ => @Finset.univ _ i) (Subsingleton.elim _ _)
      · intro e _
        rfl
    | inr k =>
      exact (full_active_edge_length_row_le n (S k) B (A k) (Δ k) (D k) (ω k) μ V
        (hω k) (hωmass k) hρ0 hρ1 hv hvmin hV hμ hmass T (ht k) s).trans_eq (mul_comm _ _)
end Mixed
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def primeCellProxyCoefficient (L S Y : ℝ) : ℝ :=
  ((primeBand Y (Real.exp (L^(-S))*Y)).card : ℝ) /
    (roughBand Y (Real.exp (L^(-S))*Y) (Real.exp (Real.sqrt L))).card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_prime_cell_proxy_bound {a : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 < C ∧ ∀ S : ℝ, ∀ᶠ L : ℝ in atTop, ∀ Y : ℝ,
      Real.exp (a*L) ≤ Y →
      0 ≤ primeCellProxyCoefficient L S Y ∧ primeCellProxyCoefficient L S Y ≤ 1 ∧
      primeCellProxyCoefficient L S Y ≤
        C/(L*(∏ p ∈ primeBand 0 (Real.exp (Real.sqrt L)), (1-1/(p : ℝ)))) := by
  obtain ⟨C, hC, hprime⟩ := exists_prime_logarithmic_cell_upper ha
  refine ⟨2*C, by positivity, ?_⟩
  intro S
  filter_upwards [hprime S, eventually_rough_logarithmic_cell_count_pos ha S,
    eventually_sqrt_le_dyadic_scale ha 0, eventually_gt_atTop (0 : ℝ)] with L hprimeL hrough hsqrt hL
  intro Y hY
  let V := ∏ p ∈ primeBand 0 (Real.exp (Real.sqrt L)), (1-1/(p : ℝ))
  let len := Real.exp (L^(-S))*Y-Y
  let P := primeBand Y (Real.exp (L^(-S))*Y)
  let R := roughBand Y (Real.exp (L^(-S))*Y) (Real.exp (Real.sqrt L))
  have hV : 0 < V := finite_prime_avoidance_product_pos _ (fun _ hp => (mem_filter.mp hp).2)
  have hR : (0 : ℝ) < R.card := Nat.cast_pos.mpr (hrough Y hY).1
  have hRlower : len*V/2 ≤ (R.card : ℝ) := (hrough Y hY).2.1
  have hW : Real.exp (Real.sqrt L) ≤ Y := by
    apply le_trans _ hY
    apply Real.exp_le_exp.mpr
    simpa only [pow_zero, div_one] using hsqrt
  have hsub : P ⊆ R := prime_band_subset_rough_band hW
  have hunit := finite_cell_count_proxy R P hsub (hrough Y hY).1
  refine ⟨hunit.1, hunit.2.1, ?_⟩
  change (P.card : ℝ)/(R.card : ℝ) ≤ (2*C)/(L*V)
  apply (div_le_iff₀ hR).mpr
  calc
    _ ≤ C*len/L := hprimeL Y hY
    _ = ((2*C)/(L*V))*(len*V/2) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left hRlower (by positivity)
end Bounty
end
section
open Finset Classical
namespace Bounty
section Mixed
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} [∀ g, Fintype (P g)]
    (n : (g : Fin N) → P g → ℕ) [∀ g p, NeZero (n g p)]
    {M : Fin N → ℕ} (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*)
    (Δ D : ∀ k c, A k c → Fin N → ℤ)
    (tag : Option (J ⊕ K))
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (τ : ∀ g, Equiv.Perm (Fin (s g).2.1.val))
end Mixed
end Bounty
end
section
open Finset Classical
namespace Bounty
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
theorem physical_joint_adjacent_visit_literal_tensor (j : Fin (n + 1))
    (activity : (g : Fin N) → ↥(P g) → Bool)
    (F : GlobalBirthJointState (fun g (p : ↥(P g)) => ZMod p.val) → ℂ)
    (s : GlobalBirthJointState (fun g (p : ↥(P g)) => ZMod p.val)) :
    globalBirthJointCutRawRow
      (physicalJointAdjacentStep C aux k L a σ τ hcompat hlist hP hdis hk β η V
        (fun _ => ρ) hV B (2 * j.val)) B B F s =
    globalBirthJointCutRawRow
      (fun g => GlobalBirthRawStep.visit (a := activity g)
        (fun _ => 0) (β g) (η g j) (V g) ρ (hV g) B) B B F s := by
  have hr :
      (fun g (K : GlobalBirthHistoryState (fun p : ↥(P g) => ZMod p.val) → ℂ)
        (u : GlobalBirthHistoryState (fun p : ↥(P g) => ZMod p.val)) =>
        globalBirthRawStepRow
          (physicalJointAdjacentStep C aux k L a σ τ hcompat hlist hP hdis hk β η V
            (fun _ => ρ) hV B (2 * j.val) g) (fun H q => K (H, q)) u.1 u.2) =
      (fun g (K : GlobalBirthHistoryState (fun p : ↥(P g) => ZMod p.val) → ℂ)
        (u : GlobalBirthHistoryState (fun p : ↥(P g) => ZMod p.val)) =>
        globalBirthRawStepRow
          (GlobalBirthRawStep.visit (a := activity g) (fun _ => 0) (β g) (η g j)
            (V g) ρ (hV g) B) (fun H q => K (H, q)) u.1 u.2) := by
    funext g K u
    exact physical_group_adjacent_finite_visit_row C aux k L a σ τ hcompat
      hlist hP hdis g (fun j => hk j g) (β g) (η g) (V g) ρ (hV g) B j
      (fun H q => K (H, q)) u.1 u.2
  unfold globalBirthJointCutRawRow globalBirthJointRawRow
  rw [hr]
end ResiduePath
end Bounty
end
section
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
      (fullPermutationMixedEventTarget n S B A Δ D (some (.inl j)) s
        ((fullPermutationGhostBirthEquiv n S B A Δ D s j).symm ⟨sk, births⟩)))
end Ghost
section Edge
variable (k : K) (sk : FullActiveEdgeSkeleton n (S k) B (A k) (Δ k) (D k) s)
    (fresh : FullActiveEdgeSamples n (S k) B (A k) (Δ k) (D k) s sk)
    (tail : FullPermutationMixedPath n S B A Δ D steps
      (fullPermutationMixedEventTarget n S B A Δ D (some (.inr k)) s
        ((fullPermutationEdgeBirthEquiv (J := J) n S B A Δ D s k).symm ⟨sk, fresh⟩)))
end Edge
end Full
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadic_prime_band_bucket (A B : ℝ) (k : ℕ) :
    dyadicNatBucket (primeBand A B) k =
      (Ioc (max ⌊A⌋₊ (2^k-1)) (min ⌊B⌋₊ (2^(k+1)-1))).filter Nat.Prime := by
  ext p
  by_cases hp : p.Prime
  · have hp0 := hp.pos
    have hk0 : 0 < 2^k := by positivity
    have hk1 : 0 < 2^(k+1) := by positivity
    simp only [dyadicNatBucket, primeBand, mem_filter, mem_Ioc, hp, and_true,
      Nat.log2_eq_iff hp.ne_zero, max_lt_iff, le_min_iff]
    omega
  · simp only [dyadicNatBucket, primeBand, mem_filter, hp, and_false, false_and]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_prime_mellin_band_power_bound (hZ : PrimitiveZeroFreeHalfPlane)
    {a C T : ℝ} (ha : 0 < a) (hC : 0 < C) (hT : 0 ≤ T) (Bsave : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ A B : ℝ, Real.exp (a*L) ≤ A → 0 ≤ B → B ≤ Real.exp (C*L) →
      ∀ (r : ℕ), 0 < r → (r : ℝ) ≤ L^T →
      ∀ χ : DirichletCharacter ℂ r, χ ≠ 1 → ∀ v : ℝ, |v| ≤ L^T →
        ‖∑ p ∈ primeBand A B, harmonicMellinWeight v p*χ (p : ZMod r)‖ ≤ L^(-Bsave) := by
  classical
  have ha2 : 0 < a/2 := by positivity
  filter_upwards [eventually_prime_interval_mellin_power_bound hZ ha2 hT (Bsave+2),
    eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (2*Real.log 2/a),
    eventually_ge_atTop (C/Real.log 2+1)] with L hprime hL1 hLa hLc
  have hL : 0 < L := zero_lt_one.trans_le hL1
  intro A B hA hB hBmax r hr hrT χ hχ v hv
  have hA0 : 0 ≤ A := (Real.exp_pos _).le.trans hA
  let F := primeBand A B
  let w := fun p : ℕ => harmonicMellinWeight v p*χ (p : ZMod r)
  have hFpos : ∀ p ∈ F, 0 < p := fun p hp => ((mem_primeBand_iff hA0 hB p).mp hp).1.pos
  have hFlow : ∀ p ∈ F, Real.exp (a*L) < (p : ℝ) := fun p hp =>
    hA.trans_lt ((mem_primeBand_iff hA0 hB p).mp hp).2.1
  have hFupper : ∀ p ∈ F, p ≤ ⌊Real.exp (C*L)⌋₊ := fun p hp =>
    Nat.le_floor (((mem_primeBand_iff hA0 hB p).mp hp).2.2.trans hBmax)
  have hcount : ((dyadicNatIndices F).card : ℝ) ≤ L^2 := by
    have hraw := dyadicNatIndices_card_le_log F ⌊Real.exp (C*L)⌋₊ hFupper
    have hNpos : 0 < ⌊Real.exp (C*L)⌋₊ := Nat.floor_pos.mpr (Real.one_le_exp (by positivity))
    have hlog : Real.log (⌊Real.exp (C*L)⌋₊ : ℝ) ≤ C*L := by
      simpa only [Real.log_exp] using Real.log_le_log (Nat.cast_pos.mpr hNpos)
        (Nat.floor_le (Real.exp_pos _).le)
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    calc
      _ ≤ Real.log (⌊Real.exp (C*L)⌋₊ : ℝ)/Real.log 2+1 := hraw
      _ ≤ (C*L)/Real.log 2+1 := add_le_add (div_le_div_of_nonneg_right hlog hlog2.le) le_rfl
      _ ≤ (C*L)/Real.log 2+L := add_le_add le_rfl hL1
      _ = (C/Real.log 2+1)*L := by ring
      _ ≤ L*L := mul_le_mul_of_nonneg_right hLc hL.le
      _ = L^2 := (pow_two L).symm
  have htwo : 2 ≤ Real.exp ((a/2)*L) := by
    apply (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 2)).mp
    have hh := (div_le_iff₀ ha).mp hLa
    nlinarith
  have hexp : 2*Real.exp ((a/2)*L) ≤ Real.exp (a*L) := by
    have hm := mul_le_mul_of_nonneg_right htwo (Real.exp_pos ((a/2)*L)).le
    have he : Real.exp ((a/2)*L)*Real.exp ((a/2)*L) = Real.exp (a*L) := by
      rw [← Real.exp_add]
      congr 1
      ring
    rwa [he] at hm
  have hbucket : ∀ k ∈ dyadicNatIndices F, ‖∑ p ∈ dyadicNatBucket F k, w p‖ ≤ L^(-(Bsave+2)) := by
    intro k hk
    obtain ⟨p, hp⟩ := (dyadicNatBucket_nonempty_iff F k).mpr hk
    have hpb := dyadicNatBucket_bounds F hFpos hp
    have hpF := (mem_dyadicNatBucket F k p).mp hp |>.1
    let Y : ℝ := (2 : ℝ)^k
    have hY0 : 0 < Y := by positivity
    have hYlow : Real.exp ((a/2)*L) ≤ Y := by
      have hpY : (p : ℝ) < 2*Y := by
        have hh : (p : ℝ) < (2 : ℝ)^(k+1) := by exact_mod_cast hpb.2
        simpa only [pow_succ, Y, mul_comm] using hh
      have hpL := hFlow p hpF
      nlinarith
    let lo := max ⌊A⌋₊ (2^k-1)
    let hi := min ⌊B⌋₊ (2^(k+1)-1)
    have hrepr : dyadicNatBucket F k = (Ioc lo hi).filter Nat.Prime := dyadic_prime_band_bucket A B k
    have hpI : p ∈ Ioc lo hi := (mem_filter.mp (hrepr ▸ hp)).1
    have hlohi : lo ≤ hi := (mem_Ioc.mp hpI).1.le.trans (mem_Ioc.mp hpI).2
    have hYm : Y ≤ (lo+1 : ℕ) := by
      have hkpos : 0 < 2^k := by positivity
      have hh : 2^k ≤ lo+1 := by dsimp [lo]; omega
      dsimp [Y]
      exact_mod_cast hh
    have hhiY : (hi : ℝ) ≤ 2*Y := by
      have hh : hi ≤ 2^(k+1) := (min_le_right _ _).trans (Nat.sub_le _ _)
      have hhR : (hi : ℝ) ≤ (2 : ℝ)^(k+1) := by exact_mod_cast hh
      simpa only [pow_succ, Y, mul_comm] using hhR
    rw [hrepr]
    exact hprime Y hYlow r hr hrT χ hχ v hv lo hi hlohi hYm hhiY
  change ‖∑ p ∈ F, w p‖ ≤ _
  rw [← sum_dyadicNatBuckets F w]
  calc
    _ ≤ ∑ k ∈ dyadicNatIndices F, ‖∑ p ∈ dyadicNatBucket F k, w p‖ := norm_sum_le _ _
    _ ≤ ∑ _k ∈ dyadicNatIndices F, L^(-(Bsave+2)) := sum_le_sum hbucket
    _ = ((dyadicNatIndices F).card : ℝ)*L^(-(Bsave+2)) := by simp only [sum_const, nsmul_eq_mul]
    _ ≤ L^2*L^(-(Bsave+2)) := mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = L^(-Bsave) := by
      rw [← Real.rpow_natCast L 2, ← Real.rpow_add hL]
      congr 1
      norm_num
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coupled_physical_ghost_marked_length_row_le
    {G : Type*} [Fintype G] [DecidableEq G] {P : G → Type*} [∀ g, Fintype (P g)]
    (n : ∀ g, P g → ℕ) (μ : ∀ g, P g → ℝ) (q ρ v : ℝ) (V ε : G → ℝ)
    (hμ : ∀ g p, 0 ≤ μ g p) (hε : ∀ g, 0 ≤ ε g)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hρ : 0 < ρ) (hv : 0 < v)
    (hD : q / ρ ^ 2 + ((1 - q) / ρ) / v ≤ 1)
    (t : G → ℕ) (B : ℕ) (d : G → ℕ)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t B) :
    (∑ sk : CoupledGhostSkeleton t B s, if ∀ g, d g ≤ (sk g).1.val then
      coupledGhostSkeletonAbsMass (fun g => physicalGhostRetention (n g) q ρ)
        (fun g => physicalGhostTermination (n g) q ρ) t B s sk *
        v ^ (∑ g, boundedGhostSkeletonOutputCount (t g) B (s g) (sk g).1 (sk g).2) *
        ∏ g, ε g ^ d g * (|(1 - q) * V g / ρ| * ∑ p, μ g p) ^ ((sk g).1.val - d g) else 0) ≤
      (∏ g, (ε g * v) ^ d g) *
        (∏ g, Real.exp ((|(1 - q) * V g / ρ| * ∑ p, μ g p) * v)) * productLengthLyapunov v s := by
  have hA : ∀ g z, 0 ≤ physicalGhostRetention (n g) q ρ z := by
    intro g z
    unfold physicalGhostRetention
    split_ifs
    · exact div_nonneg hq0 (sq_nonneg _)
    · exact zero_le_one
  have h := coupled_ghost_marked_length_row_le
    (fun g => physicalGhostRetention (n g) q ρ)
    (fun g => physicalGhostTermination (n g) q ρ) hA
    (fun g => |(1 - q) * V g / ρ| * ∑ p, μ g p) ε v
    (fun g => mul_nonneg (abs_nonneg _) (sum_nonneg fun p _ => hμ g p)) hε hv.le
    (fun g => physical_ghost_length_damping (n g) q ρ v hq1 hρ hv hD) t B d s
  simpa only [prod_mul_distrib, productLengthLyapunov] using h
end Bounty
end
section
open Classical
namespace Bounty
section Owner
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} {M : Fin N → ℕ}
    (n : ∀ g, P g → ℕ) (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*)
    (Δ D : ∀ k c, A k c → Fin N → ℤ)
    (steps : List (Option (J ⊕ K))) (u : Fin steps.length)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullPermutationMixedEvent n S B A Δ D (steps.get u) s)
end Owner
section Path
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} {M : Fin N → ℕ}
    (n : ∀ g, P g → ℕ) (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*)
    (Δ D : ∀ k c, A k c → Fin N → ℤ)
    (steps : List (Option (J ⊕ K)))
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (p : FullPermutationMixedPath n S B A Δ D steps s) (u : Fin steps.length)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable abbrev fullMixedOwnerOccurrence :=
  finiteEventPathOccurrence (FullPermutationMixedEvent n S B A Δ D)
    (fullPermutationMixedEventTarget n S B A Δ D) steps s p u
end Path
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birth_forest_equalValues_some_iff {m : ℕ} {α : Type*}
    (code : BirthForestCode m) (values : Fin m → α) :
    birthForestEqualValues code (fun i => some (values i)) ↔ birthForestEqualValues code values := by
  constructor
  · intro h i p hp
    exact Option.some.inj (h i p hp)
  · intro h i p hp
    exact congrArg some (h i p hp)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birth_labels_anchored_join_iff {m : ℕ} {α : Type*}
    (anchors : Fin m → Option (Option α)) (values : Fin m → α)
    (hvalid : ∀ i, anchors i ≠ some none) :
    birthLabelsAnchored anchors (fun i => some (values i)) ↔
      birthLabelsAnchored (fun i => (anchors i).join) values := by
  constructor
  · intro h i a ha
    cases he : anchors i with
    | none => simp [he] at ha
    | some v =>
      cases v with
      | none => exact False.elim (hvalid i he)
      | some b =>
        have hb : b = a := by simpa only [he, Option.join_some, Option.some.injEq] using ha
        subst b
        exact Option.some.inj (h i (some a) he)
  · intro h i a ha
    cases a with
    | none => exact False.elim (hvalid i ha)
    | some a =>
      exact congrArg some (h i a (by simp only [ha, Option.join_some]))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem restricted_optional_anchors_valid {N m : ℕ} {α : Type*}
    (embed : Fin m → Fin N) (code : BirthForestCode N) (values : Fin N → Option α)
    (hparents : ∀ j p, code (embed j) = some p →
      values (birthForestParentEmbedding (embed j) p) ≠ none) :
    ∀ j, restrictedBirthAnchors embed code values j ≠ some none := by
  intro j
  cases hc : code (embed j) with
  | none => simp [restrictedBirthAnchors, hc]
  | some p =>
    by_cases he : ∃ k : Fin j.val,
      embed (birthForestParentEmbedding j k) = birthForestParentEmbedding (embed j) p
    · simp [restrictedBirthAnchors, hc, he]
    · simpa only [restrictedBirthAnchors, hc, if_neg he, ne_eq, Option.some.injEq]
        using hparents j p hc
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem owner_optional_forest_past_iff {N m L : ℕ} {α : Type*}
    (embed : Fin m → Fin N) (hstrict : StrictMono embed)
    (owner : Fin N → Fin L) (hmono : Monotone owner) (u : Fin L)
    (howner : ∀ j, owner (embed j) = u) (performed : Fin N → Prop)
    (hcover : ∀ i, performed i → owner i = u → i ∈ Set.range embed)
    (code : BirthForestCode N) (values history : Fin N → Option α)
    (localValues : Fin m → α)
    (hlocal : ∀ j, values (embed j) = some (localValues j))
    (hchildren : ∀ i, owner i = u → code i ≠ none → performed i)
    (hparents : ∀ j p, code (embed j) = some p →
      performed (birthForestParentEmbedding (embed j) p))
    (hpresent : ∀ i, performed i → values i ≠ none)
    (hpast : ∀ i, owner i < u → values i = history i) :
    (∀ i, owner i = u → ∀ p, code i = some p →
      values i = values (birthForestParentEmbedding i p)) ↔
    birthForestEqualValues (restrictedBirthCode embed code) localValues ∧
      birthLabelsAnchored (fun j => (restrictedBirthAnchors embed code history j).join) localValues := by
  have ha := restricted_birth_anchors_past_local embed hstrict owner hmono u howner
    performed hcover code hparents values history hpast
  have hv := restricted_optional_anchors_valid embed code values
    (fun j p hp => hpresent _ (hparents j p hp))
  rw [owner_restricted_birth_forest_past_iff embed hstrict owner hmono u howner
    performed hcover code values history hchildren hparents hpast]
  have hl : values ∘ embed = fun j => some (localValues j) := funext hlocal
  rw [hl, birth_forest_equalValues_some_iff]
  rw [birth_labels_anchored_join_iff _ _ (by intro j; rw [← ha]; exact hv j)]
end Bounty
end
section
open Finset Filter
open scoped Classical Topology
namespace Bounty
end Bounty
end
section
open Finset Classical
namespace Bounty
section
variable {G : Type*} [Fintype G] [dG : DecidableEq G]
  {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ)
  {M : G → ℕ} (S : ∀ g, Finset (Fin (M g))) (B : ℕ)
  {A : SharedActiveLabels P S → Type*} [∀ c, Fintype (A c)]
  (Δ D : ∀ c, A c → G → ℤ) (ω : ∀ c, A c → ℝ)
  (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
  {R : Type*} (τ : ∀ c, A c → R ≃ R)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_active_storage_aimeBeyond_eq_sum
    (f : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B → R → ℂ)
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) (r : R) :
    fullActiveStorageExternal n S B Δ D ω μ ρ V τ f x r =
      fullActiveExternalCoefficientAction n S B A Δ D ω μ ρ V τ
        (fun _ _ e => if (∀ g, (e.2 g).2.1 = ∅) ∧ (∃ g, (e.2 g).1 ≠ ∅)
          then 1 else 0) f x r := by
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  unfold fullActiveStorageExternal equivExternalFiberAverage finiteExternalFiberAverage
    unrestrictedStorageOnlyProduct fullActiveExternalCoefficientAction
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro a _
  dsimp only
  rw [unrestricted_coupled_cutoff_eq_joint_event_sum]
  simp only [mul_sum, fullActiveEdgeEventWeight, fullActiveEdgeEventTarget,
    Complex.ofReal_mul, mul_assoc]
  apply sum_congr
  · exact congrArg (fun i : Fintype _ => @Finset.univ _ i) (Subsingleton.elim _ _)
  · intro e _; rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_active_reverse_promotion_aimeBeyond_eq_sum
    (f : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B → R → ℂ)
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) (r : R) :
    fullActiveReversePromotionExternal n S B Δ D ω μ ρ V τ f x r =
      fullActiveExternalCoefficientAction n S B A (fun c a g => -Δ c a g) D ω μ ρ V
        (fun c a => (τ c a).symm)
        (fun _ _ e => ((∏ g, V g ^ (e.2 g).2.1.card / V g ^ (e.2 g).1.card : ℝ) : ℂ) *
          (if (∀ g, (e.2 g).1 = ∅) ∧ (∃ g, (e.2 g).2.1 ≠ ∅) then 1 else 0))
        f x r := by
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  unfold fullActiveReversePromotionExternal equivExternalFiberAverage finiteExternalFiberAverage
    unrestrictedReversePromotionOnlyProduct fullActiveExternalCoefficientAction
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro a _
  dsimp only
  rw [unrestricted_coupled_cutoff_eq_joint_event_sum]
  simp only [mul_sum, fullActiveEdgeEventWeight, fullActiveEdgeEventTarget,
    Complex.ofReal_mul, mul_assoc]
  apply sum_congr
  · exact congrArg (fun i : Fintype _ => @Finset.univ _ i) (Subsingleton.elim _ _)
  · intro e _; rfl
end
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section
variable {A G R : Type*} [Fintype A] [Fintype G] [Fintype R] [DecidableEq G]
  {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
  (Δ D : A → G → ℤ) (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
  (t : G → ℕ) (B : ℕ) (π : A → ℝ) (τ : A → R ≃ R)
end
end Bounty
end
section
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_memory_labeled_group_factor
    {G I : Type*} [Fintype G] [dG : DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ}
    (small : G → Prop) (V : G → ℝ) (patterns : Finset I)
    (C : I → G → Finset (Fin J)) (ζ : I → ℝ)
    (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (a : PhysicalEdgeLabels P J ell patterns C) (L R : PhysicalMarkLists P J ell) :
    physicalMemoryLabeledScalar V patterns C ζ K a L R =
      physicalMemoryLabeledScalar (fun g : {g // small g} => V g.val) patterns
        (fun i g => C i g.val) (fun _ => 0) (fun _ _ _ _ => 1)
        (physicalRestrictedEdge small patterns C a) (fun g => L g.val) (fun g => R g.val) *
      physicalMemoryLabeledScalar (fun g : {g // ¬small g} => V g.val) patterns
        (fun i g => C i g.val) (fun _ => 0)
        (physicalFixedEdgeBigCoefficient small patterns C ζ K a L R)
        (physicalRestrictedEdge (fun g => ¬small g) patterns C a)
        (fun g => L g.val) (fun g => R g.val) := by
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  have hn := physical_permutation_group_normalization small J ell
  simp only [physicalMemoryLabeledScalar, physicalRestrictedEdge,
    ← physical_permute_group_restrict,
    physical_fixed_edge_big_coefficient_apply, physical_phase_zero_frequency, mul_one]
  simp only [← Nat.card_eq_fintype_card] at hn ⊢
  rw [hn, physical_list_admissible_group_split small,
    physical_aux_mass_group_split small, physical_D_group_split small]
  by_cases hs : physicalListAdmissible (fun g : {g // small g} => C a.2.2.1.val g.val)
      (fun g => a.2.2.2 g.val) (fun g => physicalPermuteLabels a.1 L g.val)
      (fun g => physicalPermuteLabels a.2.1 R g.val)
  · by_cases hb : physicalListAdmissible (fun g : {g // ¬small g} => C a.2.2.1.val g.val)
        (fun g => a.2.2.2 g.val) (fun g => physicalPermuteLabels a.1 L g.val)
        (fun g => physicalPermuteLabels a.2.1 R g.val)
    · simp only [hs, hb, and_self, if_true, Complex.ofReal_mul]
      ring
    · simp only [hs, hb, and_false, if_false, if_true, mul_zero]
  · simp only [hs, false_and, if_false, mul_zero, zero_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_partial_memory_labeled_group_factor
    {G I : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ}
    (small : G → Prop) (V : G → ℝ) (patterns : Finset I)
    (C : I → G → Finset (Fin J)) (ζ : I → ℝ)
    (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (a : PhysicalEdgeLabels P J ell patterns C) (L R : PhysicalMarkLists P J ell) :
    (physicalCompletionMass (fun g : {g // small g} => V g.val)
      (fun g => C a.2.2.1.val g.val) ell : ℂ) *
      physicalMemoryLabeledScalar V patterns C ζ K a L R =
      physicalBareLabeledScalar (fun g : {g // small g} => V g.val) patterns
        (fun i g => C i g.val) (fun _ => 0) (fun _ _ _ _ => 1)
        (physicalRestrictedEdge small patterns C a) (fun g => L g.val) (fun g => R g.val) *
      physicalMemoryLabeledScalar (fun g : {g // ¬small g} => V g.val) patterns
        (fun i g => C i g.val) (fun _ => 0)
        (physicalFixedEdgeBigCoefficient small patterns C ζ K a L R)
        (physicalRestrictedEdge (fun g => ¬small g) patterns C a)
        (fun g => L g.val) (fun g => R g.val) := by
  rw [physical_memory_labeled_group_factor small, physical_memory_labeled_scalar_factor]
  simp only [physical_restricted_edge_pattern, mul_assoc]
end Bounty
end
section
open Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_ordinary_theta_scaled_power_bound {a K : ℝ}
    (ha : 0 < a) (hK : 0 ≤ K) :
    ∀ᶠ L : ℝ in atTop, ∀ x : ℝ, Real.exp (a*L) ≤ x →
      |Chebyshev.theta x-x| ≤ a^(-K)*L^(-K)*x := by
  filter_upwards [eventually_ordinary_theta_uniform_log_power_bound ha K,
    eventually_gt_atTop (0 : ℝ)] with L hraw hL
  intro x hx
  have hx0 : 0 < x := (Real.exp_pos _).trans_le hx
  have hlog : a*L ≤ Real.log x := by
    have hh := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at hh
  have hp := Real.rpow_le_rpow_of_nonpos (mul_pos ha hL) hlog (neg_nonpos.mpr hK)
  calc
    _ ≤ x*(Real.log x)^(-K) := hraw x hx
    _ ≤ x*(a*L)^(-K) := mul_le_mul_of_nonneg_left hp hx0.le
    _ = _ := by rw [Real.mul_rpow ha.le hL.le]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_ordinary_prime_logarithmic_cell_asymptotic {a S : ℝ}
    (ha : 0 < a) (hS : 0 ≤ S) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ L : ℝ in atTop, ∀ Y : ℝ, Real.exp (a*L) ≤ Y →
      |((primeBand Y (Real.exp (L^(-S))*Y)).card : ℝ) -
        ((Real.exp (L^(-S))-1)*Y)/Real.log Y| ≤
        (C/L) * (((Real.exp (L^(-S))-1)*Y)/Real.log Y) := by
  let A := a^(-(S+1))
  let C := 4*A+1/a
  have hA : 0 < A := Real.rpow_pos_of_pos ha _
  have hC : 0 < C := by dsimp [C]; positivity
  refine ⟨2*C, by positivity, ?_⟩
  filter_upwards [eventually_ordinary_theta_scaled_power_bound ha
      (show 0 ≤ S+1 by linarith), eventually_ge_atTop (1 : ℝ)] with L hraw hL1
  intro Y hY
  have hL : 0 < L := zero_lt_one.trans_le hL1
  have hY0 : 0 < Y := (Real.exp_pos _).trans_le hY
  have hY1 : 1 < Y := (Real.one_lt_exp_iff.mpr (mul_pos ha hL)).trans_le hY
  have hδ0 : 0 < L^(-S) := Real.rpow_pos_of_pos hL _
  have hδ1 : L^(-S) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hL1 (neg_nonpos.mpr hS)
  let B := Real.exp (L^(-S))*Y
  have hYB : Y ≤ B := by
    dsimp [B]
    exact le_mul_of_one_le_left hY0.le (Real.one_le_exp hδ0.le)
  have hB3 : B ≤ 3*Y := by
    dsimp [B]
    apply mul_le_mul_of_nonneg_right _ hY0.le
    exact (Real.exp_le_exp.mpr hδ1).trans (by linarith [Real.exp_one_lt_three])
  have hH : 0 ≤ B-Y := sub_nonneg.mpr hYB
  have hwidth : L^(-S)*Y ≤ B-Y := by
    have hh := Real.add_one_le_exp (L^(-S))
    have hm := mul_le_mul_of_nonneg_right hh hY0.le
    dsimp [B]
    nlinarith
  have hpow : L^(-(S+1)) = L^(-S)/L := by
    rw [show -(S+1) = -S + (-1 : ℝ) by ring, Real.rpow_add hL, Real.rpow_neg_one]
    ring
  have hθY := hraw Y hY
  have hθB := hraw B (hY.trans hYB)
  have hθ : |(Chebyshev.theta B-Chebyshev.theta Y)-(B-Y)| ≤ (C/L)*(B-Y) := by
    have hid : (Chebyshev.theta B-Chebyshev.theta Y)-(B-Y) =
        (Chebyshev.theta B-B)-(Chebyshev.theta Y-Y) := by ring
    rw [hid]
    calc
      _ ≤ |Chebyshev.theta B-B|+|Chebyshev.theta Y-Y| := abs_sub _ _
      _ ≤ A*L^(-(S+1))*B+A*L^(-(S+1))*Y := add_le_add hθB hθY
      _ ≤ A*L^(-(S+1))*(3*Y)+A*L^(-(S+1))*Y := by
        gcongr
      _ = (4*A/L)*(L^(-S)*Y) := by rw [hpow]; ring
      _ ≤ (4*A/L)*(B-Y) := mul_le_mul_of_nonneg_left hwidth (by positivity)
      _ ≤ (C/L)*(B-Y) := by
        apply mul_le_mul_of_nonneg_right _ hH
        apply div_le_div_of_nonneg_right _ hL.le
        dsimp [C]
        linarith [one_div_pos.mpr ha]
  have hlogY : a*L ≤ Real.log Y := by
    have hh := Real.log_le_log (Real.exp_pos _) hY
    rwa [Real.log_exp] at hh
  have hscale : 1 ≤ (C/L)*Real.log Y := by
    calc
      _ = ((1/a)/L)*(a*L) := by field_simp
      _ ≤ (C/L)*(Real.log Y) := by
        apply mul_le_mul _ hlogY (by positivity) (by positivity)
        apply div_le_div_of_nonneg_right _ hL.le
        dsimp [C]
        linarith [one_div_pos.mpr ha]
  have hlogB : Real.log B ≤ (1+C/L)*Real.log Y := by
    have heq : Real.log B = L^(-S)+Real.log Y := by
      dsimp [B]
      rw [Real.log_mul (Real.exp_ne_zero _) hY0.ne', Real.log_exp]
    rw [heq]
    nlinarith
  have hh := ordinary_prime_band_relative_error hY1 hYB
    (show 0 ≤ C/L by positivity) hθ hlogB
  have heq : B-Y = (Real.exp (L^(-S))-1)*Y := by dsimp [B]; ring
  rw [heq] at hh
  convert hh using 1 <;> ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_ordinary_prime_logarithmic_cell_relative_error {a S ε : ℝ}
    (ha : 0 < a) (hS : 0 ≤ S) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ Y : ℝ, Real.exp (a*L) ≤ Y →
      |((primeBand Y (Real.exp (L^(-S))*Y)).card : ℝ) -
        ((Real.exp (L^(-S))-1)*Y)/Real.log Y| ≤
        ε * (((Real.exp (L^(-S))-1)*Y)/Real.log Y) := by
  obtain ⟨C, hC, hbound⟩ := exists_ordinary_prime_logarithmic_cell_asymptotic ha hS
  filter_upwards [hbound, eventually_ge_atTop (C/ε),
    eventually_ge_atTop (1 : ℝ)] with L hL hlarge hL1
  intro Y hY
  have hL0 : 0 < L := zero_lt_one.trans_le hL1
  have hY0 : 0 < Y := (Real.exp_pos _).trans_le hY
  have hY1 : 1 < Y := (Real.one_lt_exp_iff.mpr (mul_pos ha hL0)).trans_le hY
  have hδ : 0 ≤ L^(-S) := (Real.rpow_pos_of_pos hL0 _).le
  have hmain : 0 ≤ ((Real.exp (L^(-S))-1)*Y)/Real.log Y := by
    apply div_nonneg _ (Real.log_pos hY1).le
    exact mul_nonneg (sub_nonneg.mpr (Real.one_le_exp hδ)) hY0.le
  have hsmall : C/L ≤ ε := by
    apply (div_le_iff₀ hL0).mpr
    have hh := (div_le_iff₀ hε).mp hlarge
    nlinarith
  exact (hL Y hY).trans (mul_le_mul_of_nonneg_right hsmall hmain)
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_active_aimeBeyond_fiber_average_symmetric
    {G : Type*} [DecidableEq G] {P Z : G → Type*}
    {M : G → ℕ} (S : ∀ g, Finset (Fin (M g))) (B : ℕ)
    {A : SharedActiveLabels P S → Type*} [∀ c, Fintype (A c)]
    (ω : ∀ c, A c → ℝ)
    (T : ∀ c, A c →
      (ProductBoundedOrderedState P Z (fun g => (S g)ᶜ.card) B → ℂ) →
      ProductBoundedOrderedState P Z (fun g => (S g)ᶜ.card) B → ℂ)
    {R : Type*} (τ : ∀ c, A c → R ≃ R)
    (hT : ∀ c a F, ProductMemorySymmetric F → ProductMemorySymmetric (T c a F))
    (f : ProductBoundedOrderedState P Z M B → R → ℂ)
    (hf : ∀ r, ProductMemorySymmetric (fun x => f x r)) :
    ∀ r, ProductMemorySymmetric (fun x =>
      equivExternalFiberAverage (productActiveMemorySplit S B) ω T τ f x r) := by
  intro r x g σ
  unfold equivExternalFiberAverage
  dsimp only
  rw [productActiveMemorySplit_permute S B x g σ]
  unfold finiteExternalFiberAverage
  apply sum_congr rfl
  intro a _
  apply congrArg (fun z : ℂ => (ω (productActiveMemorySplit S B x).1 a : ℂ) * z)
  exact hT (productActiveMemorySplit S B x).1 a _
    (productActiveMemorySlice_symmetric S B
      (fun y => f y (τ (productActiveMemorySplit S B x).1 a r))
      (hf _) (productActiveMemorySplit S B x).1)
    (productActiveMemorySplit S B x).2 g σ
section
variable {G : Type*} [Fintype G] [DecidableEq G]
  {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
  {M : G → ℕ} (S : ∀ g, Finset (Fin (M g))) (B : ℕ)
  {A : SharedActiveLabels P S → Type*} [∀ c, Fintype (A c)]
  (Δ D : ∀ c, A c → G → ℤ) (ω : ∀ c, A c → ℝ)
  (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
  {R : Type*} (τ : ∀ c, A c → R ≃ R)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_active_storage_aimeBeyond_symmetric
    (f : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B → R → ℂ)
    (hf : ∀ r, ProductMemorySymmetric (fun x => f x r)) :
    ∀ r, ProductMemorySymmetric (fun x =>
      fullActiveStorageExternal n S B Δ D ω μ ρ V τ f x r) := by
  exact full_active_aimeBeyond_fiber_average_symmetric S B ω _ τ
    (fun c a F hF => unrestricted_storage_only_product_symmetric n (Δ c a) (D c a)
      μ ρ V (fun g => (S g)ᶜ.card) B F hF) f hf
end
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section
variable {S G : Type*} [Fintype S] [Fintype G] [dG : DecidableEq G]
  {Ps : S → Finset ℕ} {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : G → ℕ}
  (shared : ∀ g, Finset (Fin (M g))) (B : ℕ)
  (Δ D : PhysicalSharedLists Ps J → SharedActiveLabels P shared → G → ℤ)
  (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
  (kbig : SharedActiveLabels P shared → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSmallBigFullWeight (_r : PhysicalResidues Ps)
    (d : PhysicalSharedLists Ps J)
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : PhysicalSmallBigFullEvent n shared B Δ D d x) : ℝ :=
  fullActiveEdgeEventWeight n shared B (fun _ => Unit) (fun c _ => Δ d c)
    (fun c _ => D d c) (fun _ _ => 1) μ ρ V x e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSmallBigFullPhasedAction (Vs : S → ℝ) (q : ℝ)
    (Φ : ∀ s : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B),
      PhysicalSmallBigEvent (PhysicalSmallBigFullEvent n shared B Δ D) s → ℂ)
    (F : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) → ℂ) :=
  physicalSmallBigPhasedAction Vs q (PhysicalSmallBigFullEvent n shared B Δ D)
    (physicalSmallBigFullTarget n shared B Δ D)
    (physicalSmallBigFullWeight n shared B Δ D μ ρ V)
    (fun x => kbig (productActiveMemorySplit shared B x).1) Φ F
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [Fintype S] [DecidableEq G] [∀ g, Fintype (P g)] in
theorem physical_small_big_full_weight_nonneg
    (hμ : ∀ g p, 0 ≤ μ g p) (hρ : 0 ≤ ρ) (hV : ∀ g, 0 ≤ V g)
    (r : PhysicalResidues Ps) (d : PhysicalSharedLists Ps J)
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : PhysicalSmallBigFullEvent n shared B Δ D d x) :
    0 ≤ physicalSmallBigFullWeight n shared B Δ D μ ρ V r d x e := by
  exact fullActiveEdgeEventWeight_nonneg n shared B (fun _ => Unit) _ _ _ μ ρ V
    (fun _ _ => zero_le_one) hμ hρ hV x e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_full_positive_eq (Vs : S → ℝ) (q : ℝ)
    (aux : PhysicalAuxLabels Ps (fun _ => (∅ : Finset (Fin J))))
    (F : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) → ℂ) :
    physicalSmallBigAction Vs q 0 aux (fun _ => 1)
      (PhysicalSmallBigFullEvent n shared B Δ D)
      (physicalSmallBigFullTarget n shared B Δ D)
      (physicalSmallBigFullCoefficient n shared B Δ D μ ρ V (fun _ _ _ _ => 1))
      (fun x => kbig (productActiveMemorySplit shared B x).1) F =
    physicalSmallBigFullPhasedAction n shared B Δ D μ ρ V kbig Vs q (fun _ _ => 1) F := by
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  funext s
  unfold physicalSmallBigAction physicalSmallBigFullPhasedAction physicalSmallBigPhasedAction
  apply sum_congr rfl
  intro e _
  change physicalSmallBigEventWeight Vs q 0 aux (fun _ => 1)
    (PhysicalSmallBigFullEvent n shared B Δ D)
    (fun r d x e => (physicalSmallBigFullWeight n shared B Δ D μ ρ V r d x e : ℂ) * 1)
    (fun x => kbig (productActiveMemorySplit shared B x).1) s e * _ = _
  rw [physical_small_big_event_weight_phase]
  simp only [physicalPhase, zero_mul, Complex.ofReal_zero, Complex.exp_zero, mul_one]
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_physical_small_big_phased_energy_bound
    {q vs : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hvs : 0 < vs) (ell : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ (S G : Type) [Fintype S] [DecidableEq S]
      [Fintype G] [DecidableEq G]
      (Ps : S → Finset ℕ) [∀ p : PhysicalPrime Ps, NeZero p.2.val]
      (P : G → Type) [∀ g, Fintype (P g)] (n : ∀ g, P g → ℕ)
      [∀ g p, NeZero (n g p)] (J : ℕ) (M : G → ℕ)
      (shared : ∀ g, Finset (Fin (M g))) (B : ℕ)
      (Δ D : PhysicalSharedLists Ps J → SharedActiveLabels P shared → G → ℤ)
      (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
      (kbig : SharedActiveLabels P shared → ℤ)
      (Vs : S → ℝ), (∀ s, vs ≤ Vs s) →
      ∀ (_aux : PhysicalAuxLabels Ps (fun _ => (∅ : Finset (Fin J))))
        (v vmin vmax : ℝ), 0 < ρ → ρ < 1 → 1 < v → 0 < vmin →
      (∀ g, vmin ≤ V g) → (∀ g, V g ≤ vmax) →
      (∀ g p, 0 ≤ μ g p) → (∀ g, ∑ p, μ g p ≤ 2) →
      ∀ (T : ℕ), (∀ g, (shared g)ᶜ.card ≤ T) →
      ∀ (Φ : ∀ s : PhysicalSmallBigState Ps J ell
        (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B),
        PhysicalSmallBigEvent (PhysicalSmallBigFullEvent n shared B Δ D) s → ℂ)
        (H : ℝ), 0 ≤ H → (∀ s e, ‖Φ s e‖ ≤ H) →
      ∀ (F : PhysicalSmallBigState Ps J ell
        (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) → ℂ),
      (∀ s, ProductMemorySymmetric (fun x => F (s, x))) →
      physicalSmallBigEnergy Vs (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
        (physicalSmallBigFullPhasedAction n shared B Δ D μ ρ V kbig Vs q Φ F) ≤
        H ^ 2 * (A ^ (2 * Fintype.card S) *
          unrestrictedEdgeEnergyBound ρ v vmin vmax T ^ Fintype.card G) *
          physicalSmallBigEnergy Vs (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g))) F := by
  obtain ⟨A, hA, hbound⟩ := exists_physical_small_big_full_energy_bound hq0 hq1 hvs ell
  refine ⟨A, hA, ?_⟩
  intro S G _ dS _ dG
  cases Subsingleton.elim dS (Classical.typeDecidableEq S)
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  intro Ps _ P _ n _ J M shared B Δ D μ ρ V kbig Vs hVs aux
    v vmin vmax hρ0 hρ1 hv hvmin hVlo hVhi hμ hmass T ht Φ H hH hΦ F hF
  let W : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B → ℝ :=
    productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g))
  have hW : ∀ x, 0 ≤ W x := productMemoryWeight_nonneg μ _ hμ (fun g z => hμ g z.1)
  have hVs' : ∀ s, 0 < Vs s := fun s => hvs.trans_le (hVs s)
  have hFn : ∀ s, ProductMemorySymmetric (fun x => complexNormEnvelope F (s, x)) := by
    intro s x g τ
    exact congrArg (fun z : ℂ => (‖z‖ : ℂ)) (hF s x g τ)
  have hp := hbound S G Ps P n J M shared B Δ D μ ρ V kbig Vs hVs
    0 aux (fun _ => 1) 1 zero_le_one (by intro; simp only [norm_one, le_refl])
    v vmin vmax hρ0 hρ1 hv hvmin hVlo hVhi hμ hmass T ht
    (fun _ _ _ _ => 1) 1 zero_le_one (by intros; simp only [norm_one, le_refl])
    (complexNormEnvelope F) hFn
  rw [physical_small_big_full_positive_eq] at hp
  simp only [one_pow, mul_one, one_mul] at hp
  rw [← physical_small_big_energy_eq, ← physical_small_big_energy_eq,
    complexNormEnvelope_energy] at hp
  rw [← physical_small_big_energy_eq, ← physical_small_big_energy_eq]
  apply finite_weighted_energy_of_scaled_norm (physicalSmallBigMeasure Vs W)
    (physical_small_big_measure_nonneg Vs hVs' W hW) H hH
    (A ^ (2 * Fintype.card S) * unrestrictedEdgeEnergyBound ρ v vmin vmax T ^ Fintype.card G)
    F _ _ _ hp
  intro s
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hH]
  change ‖physicalSmallBigPhasedAction _ _ _ _ _ _ Φ F s‖ ≤
    H * ‖physicalSmallBigPhasedAction _ _ _ _ _ _ (fun _ _ => 1)
      (fun y => (‖F y‖ : ℂ)) s‖
  rw [physical_small_big_positive_norm Vs hVs' q _ _ _
    (physical_small_big_full_weight_nonneg n shared B Δ D μ ρ V hμ hρ0.le
      (fun g => (hvmin.trans_le (hVlo g)).le))]
  exact physical_small_big_phase_norm_le Vs hVs' q _ _ _
    (physical_small_big_full_weight_nonneg n shared B Δ D μ ρ V hμ hρ0.le
      (fun g => (hvmin.trans_le (hVlo g)).le)) _ Φ H hΦ F s
end Bounty
end
section
open Finset Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_active_reverse_promotion_aimeBeyond_energy_le
    {G R : Type*} [Fintype G] [DecidableEq G] [Fintype R]
    {P : G → Type*} [∀ g, Fintype (P g)]
    (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
    {M : G → ℕ} (S : ∀ g, Finset (Fin (M g))) (B : ℕ)
    {A : SharedActiveLabels P S → Type*} [∀ c, Fintype (A c)]
    (Δ D : ∀ c, A c → G → ℤ) (ω : ∀ c, A c → ℝ)
    (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ) (τ : ∀ c, A c → R ≃ R)
    (hω : ∀ c a, 0 ≤ ω c a) (hωmass : ∀ c, ∑ a, ω c a ≤ 1)
    {v vmin vmax : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hv : 1 < v)
    (hvmin : 0 < vmin) (hVlo : ∀ g, vmin ≤ V g) (hVhi : ∀ g, V g ≤ vmax)
    (hμ : ∀ g p, 0 ≤ μ g p) (hmass : ∀ g, ∑ p, μ g p ≤ 2)
    (T : ℕ) (ht : ∀ g, (S g)ᶜ.card ≤ T)
    (f : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B → R → ℂ)
    (hf : ∀ r, ProductMemorySymmetric (fun x => f x r)) :
    (∑ r, finiteWeightedEnergy (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
      (fun x => fullActiveReversePromotionExternal n S B Δ D ω μ ρ V τ f x r)) ≤
      unrestrictedEdgeEnergyBound ρ v vmin vmax T ^ Fintype.card G *
        ∑ r, finiteWeightedEnergy (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
          (fun x => f x r) := by
  apply equiv_aimeBeyond_fiber_average_energy_le (productActiveMemorySplit S B)
    (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g))) (sharedActiveWeight S μ)
    (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
    (productActiveMemorySplit_weight_symm S B μ _) (sharedActiveWeight_nonneg S μ hμ)
    (productMemoryWeight_nonneg μ _ hμ (fun g z => hμ g z.1)) ω hω hωmass _
    (fun c a => (τ c a).symm) f (pow_nonneg (unrestrictedEdgeEnergyBound_nonneg ρ v vmin vmax T) _)
  intro c a r
  exact unrestricted_reverse_promotion_only_product_energy_le n (Δ c a) (D c a) μ ρ V
    (fun g => (S g)ᶜ.card) B hρ0 hρ1 hv hvmin hVlo hVhi hμ hmass T ht _
    (productActiveMemorySlice_symmetric S B (fun x => f x r) (hf r) c)
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section
variable
  {S X : Type*}
  [sharedInstance1 : Fintype S]
  [sharedInstance2 : DecidableEq S]
include S X sharedInstance1 sharedInstance2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_average_add
    {P : S → Finset ℕ} {J ell : ℕ}
    (F G : PhysicalSmallBigState P J ell X → ℂ) :
    physicalSmallBigAverage (F + G) = physicalSmallBigAverage F + physicalSmallBigAverage G := by
  funext s
  simp only [physicalSmallBigAverage, Pi.add_apply, sum_add_distrib, mul_add]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_average_of_invariant
    {P : S → Finset ℕ} {J ell : ℕ}
    (F : PhysicalSmallBigState P J ell X → ℂ)
    (hF : ∀ (σ : PhysicalPermutations S J ell) s, F (physicalSmallBigPermutation σ s) = F s) :
    physicalSmallBigAverage F = F := by
  funext s
  unfold physicalSmallBigAverage
  simp only [hF, sum_const, card_univ, nsmul_eq_mul]
  rw [← mul_assoc, inv_mul_cancel₀, one_mul]
  exact_mod_cast (Fintype.card_ne_zero : Fintype.card (PhysicalPermutations S J ell) ≠ 0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_average_envelope_fixed
    {P : S → Finset ℕ} {J ell : ℕ}
    (F : PhysicalSmallBigState P J ell X → ℂ) :
    physicalSmallBigAverage (complexNormEnvelope (physicalSmallBigAverage F)) =
      complexNormEnvelope (physicalSmallBigAverage F) := by
  apply physical_small_big_average_of_invariant
  intro σ s
  simp only [complexNormEnvelope, physical_small_big_average_invariant]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_average_envelope_energy_le
     [Fintype X]
    {P : S → Finset ℕ} [∀ p : PhysicalPrime P, NeZero p.2.val] {J ell : ℕ}
    (V : S → ℝ) (hV : ∀ s, 0 < V s) (W : X → ℝ) (hW : ∀ x, 0 ≤ W x)
    (F : PhysicalSmallBigState P J ell X → ℂ) :
    physicalSmallBigEnergy V W (complexNormEnvelope (physicalSmallBigAverage F)) ≤
      physicalSmallBigEnergy V W F := by
  calc
    _ = physicalSmallBigEnergy V W (physicalSmallBigAverage F) := by
      simp only [physicalSmallBigEnergy, complexNormEnvelope_norm]
    _ ≤ _ := physical_small_big_average_energy_le V hV W hW F
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_average_norm_domination
    {P : S → Finset ℕ} {J ell : ℕ}
    (F G : PhysicalSmallBigState P J ell X → ℂ)
    (hdom : ∀ s, ‖F s‖ ≤ (G s).re)
    (s : PhysicalSmallBigState P J ell X) :
    ‖physicalSmallBigAverage F s‖ ≤ (physicalSmallBigAverage G s).re := by
  have hc : 0 ≤ (Fintype.card (PhysicalPermutations S J ell) : ℝ)⁻¹ :=
    inv_nonneg.mpr (Nat.cast_nonneg _)
  have hf : ‖physicalSmallBigAverage F s‖ ≤
      (Fintype.card (PhysicalPermutations S J ell) : ℝ)⁻¹ *
        ∑ σ : PhysicalPermutations S J ell, ‖F (physicalSmallBigPermutation σ s)‖ := by
    unfold physicalSmallBigAverage
    rw [norm_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
      Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hc]
    exact mul_le_mul_of_nonneg_left (norm_sum_le _ _) hc
  apply hf.trans
  calc
    _ ≤ (Fintype.card (PhysicalPermutations S J ell) : ℝ)⁻¹ *
        ∑ σ : PhysicalPermutations S J ell, (G (physicalSmallBigPermutation σ s)).re :=
      mul_le_mul_of_nonneg_left (sum_le_sum fun σ _ => hdom _) hc
    _ = _ := by
      simp only [physicalSmallBigAverage, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
        Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Complex.re_sum]
end
end Bounty
end
section
open Finset Classical
namespace Bounty
section Mixed
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*} [∀ g, Fintype (P g)]
    {M : Fin N → ℕ} (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
    (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
    (A : ∀ k, SharedActiveLabels P (S k) → Type*) [∀ k c, Fintype (A k c)]
    (Δ D : ∀ k c, A k c → Fin N → ℤ) (ω : ∀ k c, A k c → ℝ)
    (μ : ∀ g, P g → ℝ) (q : J → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
    (steps : List (Option (J ⊕ K)))
    (Q : ∀ s, FullPermutationMixedPath n S B A Δ D steps s → Prop)
    (phase : ∀ s, FullPermutationMixedPath n S B A Δ D steps s → ℂ)
    (hphase : ∀ s p, ‖phase s p‖ ≤ 1)
    (f : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B → ℂ)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
include hphase
end Mixed
end Bounty
end
section
open Finset
open scoped ComplexConjugate
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIIDiagonalEnergy (E N M H : Finset ℕ) (η : ℕ → ℕ → ℝ)
    (α aH : ℕ → ℂ) : ℝ :=
  ∑ e∈E, ∑ n∈N, η e n*(∑ v∈M ×ˢ H, ‖typeIIEquationTerm α aH e n v‖^2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIIOffDiagonalEnergy (E N M H : Finset ℕ) (η : ℕ → ℕ → ℝ)
    (α aH : ℕ → ℂ) : ℝ :=
  ∑ e∈E, ∑ n∈N, η e n*(∑ v∈M ×ˢ H,
    ∑ w∈(M ×ˢ H).filter (fun w => v.1≠w.1),
      (typeIIEquationTerm α aH e n v * conj (typeIIEquationTerm α aH e n w)).re)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_energy_split (E N M H : Finset ℕ) (η : ℕ → ℕ → ℝ)
    (α aH : ℕ → ℂ) (hE : ∀ e∈E, 0<e) :
    (∑ e∈E, ∑ n∈N, η e n*‖typeIIInnerSum M H α aH e n‖^2) =
      typeIIDiagonalEnergy E N M H η α aH+typeIIOffDiagonalEnergy E N M H η α aH := by
  unfold typeIIDiagonalEnergy typeIIOffDiagonalEnergy
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro e he
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro n hn
  rw [typeII_inner_norm_sq_split M H α aH (hE e he), mul_add]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_diagonal_energy_bound (E N M H : Finset ℕ) (X : ℕ)
    (η : ℕ → ℕ → ℝ) (α aH : ℕ → ℂ) {A B C : ℝ}
    (hC : 0≤C)
    (hE : ∀ e∈E, 0<e) (hH : ∀ h∈H, 0<h)
    (hM : ∀ m∈M, 0 < m) (hN : ∀ n∈N, 0 < n)
    (hX : ∀ m∈M, ∀ n∈N, m*n≤X)
    (hη : ∀ e∈E, ∀ n∈N, 0≤η e n ∧ η e n≤C)
    (hα : ∀ m∈M, ‖α m‖≤A)
    (haH : ∀ h∈H, ‖aH h‖≤B*(h.divisors.card : ℝ)) :
    typeIIDiagonalEnergy E N M H η α aH ≤
      C*A^2*B^2*(2*(X : ℝ)*(1+Real.log X)^15) := by
  classical
  let t : ℕ → ℕ → ℕ → ℕ → ℝ := fun e n m h =>
    if m*n=2*e*h+1 then (h.divisors.card : ℝ)^2 else 0
  have hpoint (e : ℕ) (he : e∈E) (n : ℕ) (hn : n∈N)
      (m : ℕ) (hm : m∈M) (h : ℕ) (hh : h∈H) :
      η e n*‖typeIIEquationTerm α aH e n (m,h)‖^2 ≤ C*A^2*B^2*t e n m h := by
    by_cases heq : m*n=2*e*h+1
    · simp only [typeIIEquationTerm, heq, if_pos, norm_mul, mul_pow, t]
      have ha := pow_le_pow_left₀ (norm_nonneg (α m)) (hα m hm) 2
      have hb := pow_le_pow_left₀ (norm_nonneg (aH h)) (haH h hh) 2
      have hp := mul_le_mul ha hb (sq_nonneg _) (sq_nonneg A)
      have hηp := mul_le_mul (hη e he n hn).2 hp (by positivity) hC
      nlinarith [hηp]
    · simp [typeIIEquationTerm, heq, t]
  have hsum : typeIIDiagonalEnergy E N M H η α aH ≤
      C*A^2*B^2*(∑ e∈E, ∑ n∈N, ∑ m∈M, ∑ h∈H, t e n m h) := by
    unfold typeIIDiagonalEnergy
    simp only [sum_product, mul_sum]
    apply sum_le_sum
    intro e he
    apply sum_le_sum
    intro n hn
    apply sum_le_sum
    intro m hm
    apply sum_le_sum
    intro h hh
    exact hpoint e he n hn m hm h hh
  have hswap : (∑ e∈E, ∑ n∈N, ∑ m∈M, ∑ h∈H, t e n m h) =
      ∑ m∈M, ∑ n∈N, ∑ z∈(E ×ˢ H).filter (fun z => m*n=2*z.1*z.2+1),
        (z.2.divisors.card : ℝ)^2 := by
    simp only [sum_filter, sum_product]
    change (∑ e∈E, ∑ n∈N, ∑ m∈M, ∑ h∈H, t e n m h) =
      ∑ m∈M, ∑ n∈N, ∑ e∈E, ∑ h∈H, t e n m h
    calc
      _ = ∑ e∈E, ∑ m∈M, ∑ n∈N, ∑ h∈H, t e n m h :=
        sum_congr rfl (fun e he => sum_comm)
      _ = ∑ m∈M, ∑ e∈E, ∑ n∈N, ∑ h∈H, t e n m h := sum_comm
      _ = _ := sum_congr rfl (fun m hm => sum_comm)
  rw [hswap] at hsum
  exact hsum.trans (mul_le_mul_of_nonneg_left
    (typeII_diagonal_divisor_moment E H M N X hE hH hM hN hX) (by positivity))
end Bounty
end
section
open Finset Classical Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_birthForest_two_regime_power_saving
    {a c C E G Cv Ca M Ch : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hC : 0 ≤ C) (hE : 0 ≤ E)
    (hM : 0 ≤ M) (hD : 0 ≤ G + Ca + M) (hgain : E + Cv + 2 ≤ G) :
    ∀ᶠ L : ℝ in atTop, ∀ N m : ℕ, L ^ a ≤ (N : ℝ) →
      ∀ b H A ε : ℝ, L ^ c ≤ b → (m : ℝ) ≤ L ^ M →
        0 ≤ H → H ≤ L ^ Ch → 0 ≤ A → A ≤ L ^ (C * ((N : ℝ) + 1)) →
        0 ≤ ε → (m : ℝ) ^ 2 * ε ≤ Real.exp (-b) →
        ∀ F : BirthForestCode m → ℂ,
          let r := Nat.ceil (((2 * C + (E + 1) + 1) * N * Real.log L) / b)
          (∀ code, birthForestRank code < r →
            ‖F code‖ ≤ H * L ^ ((-G + Cv) * N + Cv +
              2 * birthForestRank code * (G + Ca))) →
          (∀ code, r ≤ birthForestRank code → ‖F code‖ ≤ A * ε ^ birthForestRank code) →
          ‖∑ code : BirthForestCode m, (-1 : ℂ) ^ birthForestRank code * F code‖ ≤
            L ^ (-(E * N)) := by
  have hE1 : 0 ≤ E + 1 := by linarith
  have hgain1 : E + 1 + Cv + 1 ≤ G := by linarith
  filter_upwards [eventually_ge_atTop (2 : ℝ),
    (tendsto_rpow_atTop hc).eventually_ge_atTop (Real.log 2),
    eventually_birthForest_low_rank_power_saving ha hc hC hE1 hM hD hgain1]
    with L hL hlog hlow
  intro N m hN b H A ε hb hm hH hHb hA hAb hε hεb F
  dsimp only
  intro hF hhigh
  let r := Nat.ceil (((2 * C + (E + 1) + 1) * N * Real.log L) / b)
  have hL1 : 1 ≤ L := by linarith
  have hL0 : 0 < L := by linarith
  have hNr : (0 : ℝ) < N := (Real.rpow_pos_of_pos hL0 a).trans_le hN
  have hN1 : 1 ≤ N := by
    have hp : 0 < N := by exact_mod_cast hNr
    omega
  have hb2 : Real.log 2 ≤ b := hlog.trans hb
  have hδ0 : 0 ≤ (m : ℝ) ^ 2 * ε := by positivity
  have hδ2 : (m : ℝ) ^ 2 * ε ≤ 1 / 2 := by
    calc
      _ ≤ Real.exp (-b) := hεb
      _ ≤ Real.exp (-Real.log 2) := Real.exp_le_exp.mpr (by linarith)
      _ = 1 / 2 := by rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2)]; norm_num
  have htail := (birthForest_rank_tail_norm_le F r hA hε (by linarith) hhigh).trans
    (forest_rank_cutoff_tail (E := E + 1) N hL hC hb2 hN1 hAb hδ0 hεb)
  have hhead := hlow N m hN b H hb hm hH hHb F hF
  rw [birthForest_rank_split _ r]
  calc
    _ ≤ 2 * L ^ (-((E + 1) * N)) := (norm_add_le _ _).trans (by linarith)
    _ ≤ L ^ (N : ℝ) * L ^ (-((E + 1) * N)) := by
      apply mul_le_mul_of_nonneg_right _ (Real.rpow_pos_of_pos hL0 _).le
      calc
        2 ≤ L := hL
        _ = L ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ L ^ (N : ℝ) := Real.rpow_le_rpow_of_exponent_le hL1 (by exact_mod_cast hN1)
    _ = L ^ (-(E * N)) := by
      rw [← Real.rpow_add hL0]
      congr 1
      ring
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSmallBigJointAverage
    {S G : Type*} [Fintype S] [DecidableEq S] [Fintype G] [DecidableEq G]
    {Ps : S → Finset ℕ} {P Z : G → Type*} {J ell : ℕ} {M : G → ℕ} {B : ℕ}
    (F : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P Z M B) → ℂ) :=
  physicalSmallBigAverage (fun s => fullActiveAverage (fun x => F (s.1, x)) s.2)
section
variable
  {S G : Type*}
  [sharedInstance1 : Fintype S]
  [sharedInstance2 : DecidableEq S]
  [sharedInstance3 : Fintype G]
  [sharedInstance4 : DecidableEq G]
  {Ps : S → Finset ℕ}
  {P Z : G → Type*}
  {J ell : ℕ}
  {M : G → ℕ}
  {B : ℕ}
  (F : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P Z M B) → ℂ)
include S G sharedInstance1 sharedInstance2 sharedInstance3 sharedInstance4 Ps P Z J ell M B F
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_joint_average_eq_sum
    (s : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P Z M B)) :
    physicalSmallBigJointAverage F s =
      ∑ e : PhysicalPermutations S J ell × FullActiveSlotPermutations M,
        (((Fintype.card (PhysicalPermutations S J ell) : ℝ)⁻¹ *
          fullActivePermutationWeight M e.2 : ℝ) : ℂ) *
        F ((s.1.1, physicalPermuteLabels e.1 s.1.2), fullActivePermutation e.2 s.2) := by
  simp only [physicalSmallBigJointAverage, physicalSmallBigAverage, fullActiveAverage,
    Fintype.sum_prod_type, Complex.ofReal_mul, Complex.ofReal_inv,
    Complex.ofReal_natCast, mul_sum, mul_assoc]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_joint_average_memory_symmetric
    (hF : ∀ s, ProductMemorySymmetric (fun x => F (s, x))) :
    ∀ s, ProductMemorySymmetric (fun x => physicalSmallBigJointAverage F (s, x)) := by
  apply physical_small_big_average_memory_symmetric
  intro s
  exact fullActiveAverage_symmetric (fun x => F (s, x)) (hF s)
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_joint_average_energy_le
    {S G : Type*} [Fintype S] [dS : DecidableEq S] [Fintype G] [DecidableEq G]
    {Ps : S → Finset ℕ} [∀ p : PhysicalPrime Ps, NeZero p.2.val]
    {P Z : G → Type*} [∀ g, Fintype (P g)] [∀ g, Fintype (Z g)]
    {J ell : ℕ} {M : G → ℕ} {B : ℕ}
    (Vs : S → ℝ) (hVs : ∀ s, 0 < Vs s) (μ : ∀ g, P g → ℝ) (ν : ∀ g, Z g → ℝ)
    (hμ : ∀ g p, 0 ≤ μ g p) (hν : ∀ g z, 0 ≤ ν g z)
    (F : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P Z M B) → ℂ) :
    physicalSmallBigEnergy Vs (productMemoryWeight μ ν) (physicalSmallBigJointAverage F) ≤
      physicalSmallBigEnergy Vs (productMemoryWeight μ ν) F := by
  cases Subsingleton.elim dS (Classical.typeDecidableEq S)
  apply (physical_small_big_average_energy_le Vs hVs (productMemoryWeight μ ν)
    (productMemoryWeight_nonneg μ ν hμ hν) _).trans
  have h := physical_small_big_fiber_energy_le Vs hVs (productMemoryWeight μ ν)
    F (fun s => fullActiveAverage (fun x => F (s.1, x)) s.2) 1
    (fun s => by simpa only [one_mul] using fullActiveAverage_energy_le μ ν hμ hν (fun x => F (s, x)))
  simpa only [one_mul] using h
end Bounty
end
section
open Finset Filter Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateAllocationRadius (r : ℕ) : ℝ := 3*(r : ℝ)+10
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateAllocationArgument (c L : ℝ) (r jStar : ℕ)
    (x : ∀ slot, candidateQSlotChoices c L r jStar slot) (R : ℝ)
    (take : Fin ((candidateQIndices c L).card*r) → Bool)
    (i : Fin ((candidateQIndices c L).card*r)) : ℝ :=
  (allocationPrefixResidual (fun k => log (candidateAllocationValue c L r jStar x k)) R take i -
    log (candidateAllocationValue c L r jStar x i))/(c*L/2^(candidateAllocationOrder c L r i).1.val)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_allocation_arguments_bounded {c L : ℝ} (hc : 0 < c) (hL : 0 < L)
    (hlog : 1 ≤ log L) (hlarge : 20*log L ≤ c*L) (hsmall : c ≤ 20*log L)
    {r jStar : ℕ} (hr : 6 ≤ r) (x : ∀ slot, candidateQSlotChoices c L r jStar slot)
    {R : ℝ} (hR : 0 ≤ R)
    (hcap : R ≤ smoothAllocationInventory _
      (fun i => log (candidateAllocationValue c L r jStar x i))
      (candidateAllocationActive c L r jStar)+88*log L)
    (take : Fin ((candidateQIndices c L).card*r) → Bool)
    (hweight : 0 < candidateAllocationWeight c L r jStar x R take)
    (i : Fin ((candidateQIndices c L).card*r)) :
    candidateAllocationArgument c L r jStar x R take i ∈
      Set.Icc (-candidateAllocationRadius r) (candidateAllocationRadius r) := by
  have hp := smooth_allocation_prefix_invariant _
    (fun k => log (candidateAllocationValue c L r jStar x k))
    (fun k => c*L/2^(candidateAllocationOrder c L r k).1.val)
    (candidateAllocationActive c L r jStar) R (88*log L) take
    (fun k => by positivity) hR hcap
    (candidate_allocation_room hc hL (zero_lt_one.trans_le hlog) hr x) hweight i
  have hsuffix := candidate_allocation_suffix_inventory_le (mul_nonneg hc.le hL.le) r jStar x i
  have hscale := ((candidateQIndices_geometry hc hL hlog hlarge hsmall).2
    (candidateAllocationOrder c L r i).1.val (candidateAllocationOrder c L r i).1.property).1
  have hv := candidate_Q_slot_log_bounds c L r jStar (candidateAllocationOrder c L r i) (x _).property
  have hvhi : log (candidateAllocationValue c L r jStar x i) ≤
      (6/5 : ℝ)*(c*L/2^(candidateAllocationOrder c L r i).1.val) := by
    simpa only [candidateAllocationValue, mul_div_assoc] using hv.2
  have hvlo : 0 ≤ log (candidateAllocationValue c L r jStar x i) := by
    exact (by positivity : (0 : ℝ) ≤ c*L/2^(candidateAllocationOrder c L r i).1.val).trans hv.1.le
  have hs : 0 < c*L/2^(candidateAllocationOrder c L r i).1.val := by positivity
  have hrs : 0 ≤ (r : ℝ)*(c*L/2^(candidateAllocationOrder c L r i).1.val) := by positivity
  unfold candidateAllocationArgument candidateAllocationRadius
  constructor
  · apply (le_div_iff₀ hs).mpr
    nlinarith
  · apply (div_le_iff₀ hs).mpr
    nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_allocation_arguments_bounded {c : ℝ} (hc : 0 < c)
    {r : ℕ} (hr : 6 ≤ r) :
    ∀ᶠ L : ℝ in atTop, ∀ (jStar : ℕ) (x : ∀ slot, candidateQSlotChoices c L r jStar slot)
      (R : ℝ) (take : Fin ((candidateQIndices c L).card*r) → Bool),
      0 ≤ R → R ≤ smoothAllocationInventory _
        (fun i => log (candidateAllocationValue c L r jStar x i))
        (candidateAllocationActive c L r jStar)+88*log L →
      0 < candidateAllocationWeight c L r jStar x R take →
      ∀ i, candidateAllocationArgument c L r jStar x R take i ∈
        Set.Icc (-candidateAllocationRadius r) (candidateAllocationRadius r) := by
  filter_upwards [eventually_candidateQIndices_parameters hc] with L hL
  intro jStar x R take hR hcap hw i
  exact candidate_allocation_arguments_bounded hc hL.1 hL.2.1 hL.2.2.1 hL.2.2.2
    hr x hR hcap take hw i
end Bounty
end
section
open MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_e_majorant_log_scale_eq_one {L t : ℝ} (hL : 0 < L)
    (ht : t ∈ Set.Icc ((L ^ 88)⁻¹) 1) :
    typeIIEMajorant (L ^ 88) t = 1 := by
  apply typeII_e_majorant_eq_one _ ht.2
  have hp : 0 < L ^ 88 := pow_pos hL _
  have hb := mul_le_mul_of_nonneg_left ht.1 hp.le
  simpa only [mul_inv_cancel₀ hp.ne'] using hb
end Bounty
end
section
open Filter MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem parameter_weight_le_power {P : Type*} [NormedAddCommGroup P]
    {p : P} {L a : ℝ} (hL : 1 ≤ L) (ha : 0 ≤ a) (hp : ‖p‖ ≤ L ^ a) (d : ℕ) :
    (1 + ‖p‖) ^ d ≤ 2 ^ d * L ^ (a * d) := by
  have hone : 1 ≤ L ^ a := Real.one_le_rpow hL ha
  calc
    _ ≤ (2 * L ^ a) ^ d := pow_le_pow_left₀ (by positivity) (by linarith) d
    _ = 2 ^ d * (L ^ a) ^ d := mul_pow _ _ _
    _ = 2 ^ d * L ^ (a * d) := by rw [← Real.rpow_natCast (L ^ a) d, ← Real.rpow_mul (by linarith : 0 ≤ L)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_pulled_fourier_polynomial_l1_cost {A a : ℝ} (hA : 0 ≤ A) (ha : 0 ≤ a) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ L : ℝ in atTop, ∀ p : Fin 4 → ℝ, ‖p‖ ≤ L ^ a →
      (∫ ξ : EuclideanSpace ℝ (Fin 3),
        ‖typeIIPulledFourier A (p 0) (p 1) (p 2) (p 3) ξ‖) ≤ L ^ B := by
  obtain ⟨d, C, hC, hb⟩ := typeII_pulled_fourier_l1_polynomial hA
  refine ⟨a * d + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 (C * 2 ^ d))] with L hL
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hCL : C * 2 ^ d ≤ L := (le_max_right _ _).trans hL
  intro p hp
  calc
    _ ≤ C * (1 + ‖p‖) ^ d := hb p
    _ ≤ C * (2 ^ d * L ^ (a * d)) := mul_le_mul_of_nonneg_left (parameter_weight_le_power hL1 ha hp d) hC
    _ = (C * 2 ^ d) * L ^ (a * d) := by ring
    _ ≤ L * L ^ (a * d) := mul_le_mul_of_nonneg_right hCL (Real.rpow_nonneg hL0.le _)
    _ = L ^ (a * d + 1) := by rw [Real.rpow_add hL0, Real.rpow_one]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_pulled_fourier_exists_power_cutoff {A a D : ℝ}
    (hA : 0 ≤ A) (ha : 0 ≤ a) (hD : 0 ≤ D) :
    ∃ B : ℝ, 0 < B ∧ ∀ᶠ L : ℝ in atTop, ∀ p : Fin 4 → ℝ, ‖p‖ ≤ L ^ a →
      ∀ t : EuclideanSpace ℝ (Fin 3),
        ‖(typeIIPulledCutoff A (p 0) (p 1) (p 2) (p 3) t : ℂ) -
            ∫ ξ in {ξ : EuclideanSpace ℝ (Fin 3) | ‖ξ‖ ≤ L ^ B},
              typeIIPulledFourierIntegrand A (p 0) (p 1) (p 2) (p 3) t ξ‖ ≤ L ^ (-D) := by
  obtain ⟨d, C, hC, hb⟩ := typeII_pulled_fourier_truncation_polynomial hA 1
  let B : ℝ := a * d + D + 1
  refine ⟨B, by dsimp [B]; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 (C * 2 ^ d))] with L hL
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hCL : C * 2 ^ d ≤ L := (le_max_right _ _).trans hL
  intro p hp t
  have hpower : 0 ≤ (L ^ B) ^ (-(1 : ℝ)) := Real.rpow_nonneg (Real.rpow_nonneg hL0.le _) _
  calc
    _ ≤ C * (1 + ‖p‖) ^ d * (L ^ B) ^ (-(1 : ℝ)) := by
      simpa only [Nat.cast_one] using hb p (L ^ B) (Real.rpow_pos_of_pos hL0 B) t
    _ ≤ C * (2 ^ d * L ^ (a * d)) * (L ^ B) ^ (-(1 : ℝ)) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (parameter_weight_le_power hL1 ha hp d) hC.le) hpower
    _ = (C * 2 ^ d) * (L ^ (a * d) * (L ^ B) ^ (-(1 : ℝ))) := by ring
    _ ≤ L * (L ^ (a * d) * (L ^ B) ^ (-(1 : ℝ))) :=
      mul_le_mul_of_nonneg_right hCL (mul_nonneg (Real.rpow_nonneg hL0.le _) hpower)
    _ = L ^ (-D) := by
      rw [← Real.rpow_mul hL0.le, mul_neg_one, ← Real.rpow_add hL0]
      conv_lhs => lhs; rw [← Real.rpow_one L]
      rw [← Real.rpow_add hL0]
      congr 1
      dsimp [B]
      ring
end Bounty
end
section
open Finset Filter Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_boundary_divisor_test_bound {c q : ℝ} {r : ℕ}
    (hc : 0 < c) (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1) (A D : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ L : ℝ in atTop, ∀ (jStar : ℕ) (F : ℕ → ℕ → ℂ),
      (∀ u ∈ typeIIBoundaryWindow (exp L) (L^(-B)),
        ∀ m ∈ (2*u+1).divisors, ‖F u m‖ ≤ L^A) →
      (∑ u ∈ typeIIBoundaryWindow (exp L) (L^(-B)),
        candidateCoefficient c L q r jStar u *
          ∑ m ∈ (2*u+1).divisors, ‖F u m‖) ≤ exp L * L^(-D) := by
  obtain ⟨K, hK, hcoef⟩ := exists_candidate_coefficient_divisor_bound hc hr hq0 hq1
  let B := 2*max (D+K+A) 0+18
  have hB : 1 ≤ B := by dsimp [B]; linarith [le_max_right (D+K+A) 0]
  have hBD : 2*(D+K+A)+17 ≤ B := by dsimp [B]; linarith [le_max_left (D+K+A) 0]
  refine ⟨B, hB, ?_⟩
  filter_upwards [hcoef, eventually_typeII_boundary_divisor_mass B (D+K+A) hB hBD,
    eventually_boundary_scale B hB] with L hcoeff hmass hscale
  intro jStar F hF
  have hL0 : 0 < L := zero_lt_one.trans_le hscale.1
  have hE : 1 ≤ exp L := one_le_exp hL0.le
  have hδ : 0 ≤ L^(-B) := rpow_nonneg hL0.le _
  have hsum : (∑ u ∈ typeIIBoundaryWindow (exp L) (L^(-B)),
      candidateCoefficient c L q r jStar u * ∑ m ∈ (2*u+1).divisors, ‖F u m‖) ≤
      L^(K+A) * ∑ u ∈ typeIIBoundaryWindow (exp L) (L^(-B)),
        (u.divisors.card : ℝ) * ((2*u+1).divisors.card : ℝ) := by
    rw [mul_sum]
    apply sum_le_sum
    intro u hu
    have hu0 : u ≠ 0 := Nat.ne_of_gt
      (mem_typeII_boundary_window_bounds hE hδ hscale.2.1 hu).1
    let P := (candidatePIndices c L).biUnion (candidatePBand (c*L))
    have hdiv : primePoolFreePart P u ∣ u :=
      ⟨primePoolPart P u, by simpa only [Nat.mul_comm] using
        (primePoolPart_mul_primePoolFreePart P u).symm⟩
    have hcard : ((primePoolFreePart P u).divisors.card : ℝ) ≤ (u.divisors.card : ℝ) := by
      exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd hu0 hdiv)
    have hcU : candidateCoefficient c L q r jStar u ≤ L^K*(u.divisors.card : ℝ) :=
      (hcoeff jStar u).2.trans (mul_le_mul_of_nonneg_left hcard (rpow_nonneg hL0.le _))
    have hinner : (∑ m ∈ (2*u+1).divisors, ‖F u m‖) ≤
        ((2*u+1).divisors.card : ℝ)*L^A := by
      calc
        _ ≤ ∑ _m ∈ (2*u+1).divisors, L^A := sum_le_sum (fun m hm => hF u hu m hm)
        _ = _ := by simp
    calc
      _ ≤ (L^K*(u.divisors.card : ℝ))*(((2*u+1).divisors.card : ℝ)*L^A) :=
        mul_le_mul hcU hinner (sum_nonneg (fun _ _ => norm_nonneg _)) (by positivity)
      _ = _ := by rw [rpow_add hL0]; ring
  calc
    _ ≤ L^(K+A) * ∑ u ∈ typeIIBoundaryWindow (exp L) (L^(-B)),
        (u.divisors.card : ℝ) * ((2*u+1).divisors.card : ℝ) := hsum
    _ ≤ L^(K+A) * (exp L*L^(-(D+K+A))) :=
      mul_le_mul_of_nonneg_left hmass (rpow_nonneg hL0.le _)
    _ = exp L*L^(-D) := by
      rw [mul_left_comm, ← rpow_add hL0]
      congr 2
      ring
end Bounty
end
section
open Finset
namespace Bounty
section Endpoints
variable (Q : Finset ℕ) (α β γ α' β' γ' : ℕ → ℂ)
  {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
  (hα : ∀ m, ‖α m‖ ≤ A) (hβ : ∀ p, ‖β p‖ ≤ B) (hγ : ∀ r, ‖γ r‖ ≤ C)
  (hα' : ∀ m, ‖α' m‖ ≤ A) (hβ' : ∀ p, ‖β' p‖ ≤ B) (hγ' : ∀ r, ‖γ' r‖ ≤ C)
  (S : Finset ℤ) (δ : ℤ) (d N : ℕ) (hd : d ∈ Nat.factoredNumbers Q)
  (hδ : (d : ℤ) ∣ δ) (hdiv : ∀ n ∈ S, (d : ℤ) ∣ n)
  (hS : ∀ n ∈ S, 0 ≤ n ∧ n ≤ (N : ℤ))
  (hS' : ∀ n ∈ S, 0 ≤ n + δ ∧ n + δ ≤ (N : ℤ))
include hA hB hC hα hβ hγ hα' hβ' hγ' hd hδ hdiv hS hS'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem invariant_triple_endpoint_cross_multiples :
    (∑ n ∈ S, ‖invariantTripleEndpoint Q α β γ n.natAbs‖ *
      ‖invariantTripleEndpoint Q α' β' γ' (n + δ).natAbs‖) ≤
      (A * B * C) ^ 2 * (N : ℝ) * (1 + Real.log N) ^ 15 / d := by
  have hf := invariant_triple_endpoint_int_divisible_energy Q α β γ hA hB hC hα hβ hγ
    S d N hd (fun n hn => Int.natCast_dvd.mp (hdiv n hn)) hS
  have hg := invariant_triple_endpoint_shifted_divisible_energy Q α' β' γ'
    hA hB hC hα' hβ' hγ' S δ d N hd hδ hdiv hS'
  have hsum := Real.sum_mul_le_sqrt_mul_sqrt S
    (fun n => ‖invariantTripleEndpoint Q α β γ n.natAbs‖)
    (fun n => ‖invariantTripleEndpoint Q α' β' γ' (n + δ).natAbs‖)
  apply hsum.trans
  calc
    _ ≤ Real.sqrt ((A * B * C) ^ 2 * (N : ℝ) * (1 + Real.log N) ^ 15 / d) *
        Real.sqrt ((A * B * C) ^ 2 * (N : ℝ) * (1 + Real.log N) ^ 15 / d) :=
      mul_le_mul (Real.sqrt_le_sqrt hf) (Real.sqrt_le_sqrt hg) (by positivity) (by positivity)
    _ = _ := Real.mul_self_sqrt (by positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem invariant_triple_endpoint_harmonic_multiples
    {Y K : ℝ} (hY : 0 < Y) (hK : 0 ≤ K) (hYlow : ∀ n ∈ S, Y ≤ (n : ℝ))
    (w : ℤ → ℂ) (hw : ∀ n ∈ S, ‖w n‖ ≤ K) :
    ‖∑ n ∈ S, (w n / (n : ℂ)) *
      star (invariantTripleEndpoint Q α β γ n.natAbs) *
      invariantTripleEndpoint Q α' β' γ' (n + δ).natAbs‖ ≤
      K / Y * ((A * B * C) ^ 2 * (N : ℝ) * (1 + Real.log N) ^ 15 / d) := by
  have hcross := invariant_triple_endpoint_cross_multiples Q α β γ α' β' γ'
    hA hB hC hα hβ hγ hα' hβ' hγ' S δ d N hd hδ hdiv hS hS'
  calc
    _ ≤ ∑ n ∈ S, ‖(w n / (n : ℂ)) *
        star (invariantTripleEndpoint Q α β γ n.natAbs) *
        invariantTripleEndpoint Q α' β' γ' (n + δ).natAbs‖ := norm_sum_le _ _
    _ ≤ ∑ n ∈ S, (K / Y) * (‖invariantTripleEndpoint Q α β γ n.natAbs‖ *
        ‖invariantTripleEndpoint Q α' β' γ' (n + δ).natAbs‖) := by
      apply sum_le_sum
      intro n hn
      have hn0 : (0 : ℝ) < n := hY.trans_le (hYlow n hn)
      have hnC : ‖(n : ℂ)‖ = (n : ℝ) := by
        rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn0]
      rw [norm_mul, norm_mul, norm_div, norm_star, hnC]
      have hquot : ‖w n‖ / (n : ℝ) ≤ K / Y :=
        div_le_div₀ hK (hw n hn) hY (hYlow n hn)
      nlinarith [mul_le_mul_of_nonneg_right hquot
        (mul_nonneg (norm_nonneg (invariantTripleEndpoint Q α β γ n.natAbs))
          (norm_nonneg (invariantTripleEndpoint Q α' β' γ' (n + δ).natAbs)))]
    _ = K / Y * ∑ n ∈ S, ‖invariantTripleEndpoint Q α β γ n.natAbs‖ *
        ‖invariantTripleEndpoint Q α' β' γ' (n + δ).natAbs‖ := (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left hcross (div_nonneg hK hY.le)
end Endpoints
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMellinRootCorrelation
    {G I : Type*} [Fintype G] [DecidableEq G] {P : G → Finset ℕ} {J ell : ℕ}
    (V : G → ℝ) (patterns : Finset I) (C : I → G → Finset (Fin J))
    (q : ℝ) (ζ : I → ℝ) (k : I → ℤ)
    (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (positions : Finset ℤ) (f g : ℤ → ℂ) (Ψ : ℝ → ℂ) (Z : ℝ) : ℂ := by
  classical
  exact (physicalStateMass V J ell : ℂ) *
    ∑ x ∈ physicalCutoff P J ell positions, ∑ y ∈ physicalCutoff P J ell positions,
    ∑ i ∈ patterns, ∑ aux : PhysicalAuxLabels P (C i),
      if y.1 = x.1 + k i * (physicalD (C i) x.2.val aux : ℕ) then
        Ψ ((x.1 : ℝ) / (Z * physicalD (C i) x.2.val aux)) * (x.1 : ℂ)⁻¹ *
        (starRingEnd ℂ) (f x.1) * physicalBarePatternScalar V (C i) (ζ i) (K i) aux x.2.val y.2.val *
        g y.1 * ((physicalVertexWeight x.2.val q x.1 * physicalVertexWeight y.2.val q y.1 : ℝ) : ℂ)
      else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mellin_root_as_atoms
    {G I : Type*} [Fintype G] [DecidableEq G] {P : G → Finset ℕ} {J ell : ℕ}
    (V : G → ℝ) (patterns : Finset I) (C : I → G → Finset (Fin J))
    (q : ℝ) (ζ : I → ℝ) (k : I → ℤ)
    (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (positions : Finset ℤ) (f g : ℤ → ℂ) (Ψ : ℝ → ℂ) (Z : ℝ) :
    physicalMellinRootCorrelation V patterns C q ζ k K positions f g Ψ Z =
      (physicalStateMass V J ell : ℂ) *
        ∑ a : PhysicalMellinAtom P J ell patterns C positions,
          physicalMellinAtomCoefficient V patterns C q ζ k K positions f g a *
            Ψ (physicalMellinAtomArgument Z a) := by
  classical
  unfold physicalMellinRootCorrelation
  apply congrArg (fun z : ℂ => (physicalStateMass V J ell : ℂ) * z)
  let T := fun (x y : PhysicalState P J ell) (i : I) (aux : PhysicalAuxLabels P (C i)) =>
    (if y.1 = x.1 + k i * (physicalD (C i) x.2.val aux : ℕ) then
      (x.1 : ℂ)⁻¹ * (starRingEnd ℂ) (f x.1) *
      physicalBarePatternScalar V (C i) (ζ i) (K i) aux x.2.val y.2.val * g y.1 *
      ((physicalVertexWeight x.2.val q x.1 * physicalVertexWeight y.2.val q y.1 : ℝ) : ℂ)
    else 0) * Ψ ((x.1 : ℝ) / (Z * physicalD (C i) x.2.val aux))
  have hs : (∑ a : PhysicalMellinAtom P J ell patterns C positions,
      physicalMellinAtomCoefficient V patterns C q ζ k K positions f g a *
        Ψ (physicalMellinAtomArgument Z a)) =
      ∑ x ∈ physicalCutoff P J ell positions, ∑ y ∈ physicalCutoff P J ell positions,
        ∑ i ∈ patterns, ∑ aux : PhysicalAuxLabels P (C i), T x y i aux :=
    physical_mellin_atom_sum patterns C positions T
  rw [hs]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro aux _
  dsimp only [T]
  split_ifs <;> ring
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mellin_pairing_atoms
    {G I : Type*} [Fintype G] [DecidableEq G] {P : G → Finset ℕ} {J ell : ℕ}
    (hP : ∀ g p, p ∈ P g → 0 < p)
    (V : G → ℝ) (hV : ∀ g, 0 < V g) (patterns : Finset I)
    (C : I → G → Finset (Fin J)) {q : ℝ} (hq : 0 ≤ q)
    (ζ : I → ℝ) (k : I → ℤ)
    (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (positions : Finset ℤ) (f g : ℤ → ℂ)
    (hsource : ∀ n ∈ positions, f n ≠ 0 → 0 < n)
    (X Z v : ℝ) (hZ : Z ≠ 0) :
    inner ℂ (physicalEndpointVector P V J ell q positions (physicalMellinSource X Z v f))
      (physicalHilbertOperator V patterns C q (fun i => ζ i - v) k K positions
        (physicalEndpointVector P V J ell q positions g)) =
      (X : ℂ) * (physicalStateMass V J ell : ℂ) *
        ∑ a : PhysicalMellinAtom P J ell patterns C positions,
          physicalMellinAtomCoefficient V patterns C q ζ k K positions f g a *
            physicalMellinPhase v (physicalMellinAtomArgument Z a) := by
  classical
  let T := fun (x y : PhysicalState P J ell) (i : I) (aux : PhysicalAuxLabels P (C i)) =>
    (if y.1 = x.1 + k i * (physicalD (C i) x.2.val aux : ℕ) then
      (x.1 : ℂ)⁻¹ * (starRingEnd ℂ) (f x.1) *
      physicalBarePatternScalar V (C i) (ζ i) (K i) aux x.2.val y.2.val * g y.1 *
      ((physicalVertexWeight x.2.val q x.1 * physicalVertexWeight y.2.val q y.1 : ℝ) : ℂ)
    else 0) * physicalMellinPhase v ((x.1 : ℝ) / (Z * physicalD (C i) x.2.val aux))
  have hs : (∑ a : PhysicalMellinAtom P J ell patterns C positions,
      physicalMellinAtomCoefficient V patterns C q ζ k K positions f g a *
        physicalMellinPhase v (physicalMellinAtomArgument Z a)) =
      ∑ x ∈ physicalCutoff P J ell positions, ∑ y ∈ physicalCutoff P J ell positions,
        ∑ i ∈ patterns, ∑ aux : PhysicalAuxLabels P (C i), T x y i aux := by
    exact physical_mellin_atom_sum patterns C positions T
  rw [hs, physical_endpoint_pairing_eq_bare V hV patterns C hq]
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro x hx
  apply sum_congr rfl
  intro y _
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro aux _
  dsimp only [T]
  split_ifs with ht
  · by_cases hf : f x.1 = 0
    · simp only [physical_mellin_source_zero X Z v f x.1 hf, hf, map_zero, zero_mul, mul_zero]
    · have hn : x.1 ≠ 0 := ne_of_gt
        (hsource x.1 ((mem_physical_cutoff P J ell positions x).mp hx) hf)
      rw [physical_mellin_source_edge V (C i) (ζ i) v X Z hZ (K i) aux x.2.val y.2.val
        (ne_of_gt (physical_D_pos (C i) x.2.val aux hP)) f x.1 hn]
      ring
  · simp only [mul_zero, zero_mul]
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mellin_source_norm (X Z v : ℝ) (f : ℤ → ℂ) (n : ℤ) :
    ‖physicalMellinSource X Z v f n‖ = |X / (n : ℝ)| * ‖f n‖ := by
  simp only [physicalMellinSource, norm_mul, physical_mellin_phase_norm, mul_one,
    Complex.norm_real, Real.norm_eq_abs]
end Bounty
end
section
open MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_window_fourier_moment_polynomial (M : ℕ) :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ r : ℝ,
      (∫ ξ : ℝ, ‖ξ‖ ^ M * ‖typeIIWindowFourier r ξ‖) ≤ C * (1 + |r|) ^ d := by
  obtain ⟨R, hR, hs⟩ := typeII_window_support_radius
  exact fourier_domain_moment_polynomial_of_fixed_support typeIIWindowLogSchwartz
    (fun r => 1 + |r|) (fun r => by linarith [abs_nonneg r]) R hR hs
    typeII_window_derivative_polynomial_bound M
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_window_fourier_l1_polynomial :
    ∃ (d : ℕ) (C : ℝ), 0 ≤ C ∧ ∀ r : ℝ,
      (∫ ξ : ℝ, ‖typeIIWindowFourier r ξ‖) ≤ C * (1 + |r|) ^ d := by
  simpa only [pow_zero, one_mul] using typeII_window_fourier_moment_polynomial 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_window_fourier_tail_polynomial (M : ℕ) :
    ∃ (d : ℕ) (C : ℝ), 0 < C ∧ ∀ r R : ℝ, 0 < R →
      (∫ ξ in {ξ : ℝ | R < ‖ξ‖}, ‖typeIIWindowFourier r ξ‖) ≤
        C * (1 + |r|) ^ d * R ^ (-(M : ℝ)) := by
  obtain ⟨d, C, hC, hb⟩ := typeII_window_fourier_moment_polynomial M
  refine ⟨d, C + 1, by linarith, ?_⟩
  intro r R hR
  calc
    _ ≤ (∫ ξ : ℝ, ‖ξ‖^M * ‖typeIIWindowFourier r ξ‖) / R^M :=
      schwartz_norm_tail_le_moment _ M hR
    _ ≤ (C * (1 + |r|)^d) / R^M := div_le_div_of_nonneg_right (hb r) (pow_nonneg hR.le M)
    _ ≤ ((C + 1) * (1 + |r|)^d) / R^M :=
      div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
        (pow_nonneg hR.le M)
    _ = _ := by rw [Real.rpow_neg hR.le, Real.rpow_natCast, div_eq_mul_inv]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIIWindowFourierIntegrand (r s ξ : ℝ) : ℂ :=
  Complex.exp (((2 * Real.pi * ξ * s : ℝ) : ℂ) * Complex.I) * typeIIWindowFourier r ξ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_window_fourier_integrand_norm (r s ξ : ℝ) :
    ‖typeIIWindowFourierIntegrand r s ξ‖ = ‖typeIIWindowFourier r ξ‖ := by
  rw [typeIIWindowFourierIntegrand, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_window_fourier_integrand_integrable (r s : ℝ) :
    Integrable (typeIIWindowFourierIntegrand r s) := by
  have hc : Continuous (typeIIWindowFourierIntegrand r s) := by
    unfold typeIIWindowFourierIntegrand
    apply Continuous.mul
    · fun_prop
    · exact (typeIIWindowFourier r).continuous
  apply (typeII_window_fourier_integrable r).norm.mono' hc.aestronglyMeasurable
  exact Filter.Eventually.of_forall (fun ξ => (typeII_window_fourier_integrand_norm r s ξ).le)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_window_fourier_truncation_le_tail (r R s : ℝ) :
    ‖(typeIIWindowLogCutoff r s : ℂ) -
        ∫ ξ in {ξ : ℝ | ‖ξ‖ ≤ R}, typeIIWindowFourierIntegrand r s ξ‖ ≤
      ∫ ξ in {ξ : ℝ | R < ‖ξ‖}, ‖typeIIWindowFourier r ξ‖ := by
  have hs : MeasurableSet {ξ : ℝ | ‖ξ‖ ≤ R} :=
    (isClosed_le continuous_norm continuous_const).measurableSet
  have heq : {ξ : ℝ | ‖ξ‖ ≤ R}ᶜ = {ξ : ℝ | R < ‖ξ‖} := by ext ξ; simp
  rw [typeII_window_fourier_inversion]
  change ‖(∫ ξ : ℝ, typeIIWindowFourierIntegrand r s ξ) - _‖ ≤ _
  rw [← setIntegral_compl hs (typeII_window_fourier_integrand_integrable r s), heq]
  apply (norm_integral_le_integral_norm _).trans
  exact le_of_eq (integral_congr_ae (Filter.Eventually.of_forall (fun ξ =>
    typeII_window_fourier_integrand_norm r s ξ)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_window_fourier_truncation_polynomial (M : ℕ) :
    ∃ (d : ℕ) (C : ℝ), 0 < C ∧ ∀ r R : ℝ, 0 < R → ∀ s : ℝ,
      ‖(typeIIWindowLogCutoff r s : ℂ) -
          ∫ ξ in {ξ : ℝ | ‖ξ‖ ≤ R}, typeIIWindowFourierIntegrand r s ξ‖ ≤
        C * (1 + |r|) ^ d * R ^ (-(M : ℝ)) := by
  obtain ⟨d, C, hC, hb⟩ := typeII_window_fourier_tail_polynomial M
  exact ⟨d, C, hC, fun r R hR s =>
    (typeII_window_fourier_truncation_le_tail r R s).trans (hb r R hR)⟩
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_fiber_coefficient_error_le (T : Finset ℕ) (fibers : ℕ → Finset ℕ)
    (a : ℕ → ℝ) (f g : ℕ → ℂ) (F : ℕ → ℕ → ℂ) {err : ℝ}
    (herr : 0 ≤ err) (ha : ∀ u ∈ T, 0 ≤ a u)
    (hfg : ∀ u ∈ T, ‖f u-g u‖ ≤ err*a u) :
    ‖(∑ u ∈ T, f u*∑ m ∈ fibers u, F u m) -
        ∑ u ∈ T, g u*∑ m ∈ fibers u, F u m‖ ≤
      err*(∑ u ∈ T, a u*∑ m ∈ fibers u, ‖F u m‖) := by
  rw [← sum_sub_distrib]
  apply (norm_sum_le _ _).trans
  rw [mul_sum]
  apply sum_le_sum
  intro u hu
  rw [← sub_mul, norm_mul]
  calc
    _ ≤ (err*a u)*(∑ m ∈ fibers u, ‖F u m‖) :=
      mul_le_mul (hfg u hu) (norm_sum_le _ _) (norm_nonneg _) (mul_nonneg herr (ha u hu))
    _ = _ := by ring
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedCommonIndexedPerformed
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (p : FullPermutationMixedPath n S B A Δ D steps x)
    (i : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps))) : Prop :=
  fullMixedCommonBirthPerformed n S B A Δ D steps x p (fullMixedCommonBirthOrder M B steps i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedCommonIndexedValue (encode : ((g : Fin N) × P g) → ℤ)
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (p : FullPermutationMixedPath n S B A Δ D steps x)
    (i : Fin (Fintype.card (FullMixedCommonBirthAddress M B steps))) : ℤ :=
  ((fullMixedCommonBirthLabel n S B A Δ D steps x p (fullMixedCommonBirthOrder M B steps i)).map encode).getD 0
variable [∀ g, DecidableEq (P g)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_mixed_common_path_forest_expansion {Ω : Type*}
    (paths : Finset Ω)
    (x : Ω → ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (p : ∀ ω, FullPermutationMixedPath n S B A Δ D steps (x ω))
    (hx : ∀ ω ∈ paths, FullActiveInjective (x ω))
    (encode : ((g : Fin N) × P g) → ℤ) (hencode : Function.Injective encode)
    (w : Ω → ℂ) :
    (∑ ω ∈ paths,
      (if ∀ a z, fullMixedPathBirthLabel n S B A Δ D steps (x ω) (p ω) a = some z →
        z.2 ∉ fullActiveInitialLedger (x ω) z.1 then (1 : ℂ) else 0) *
      (if ∀ a b z, fullMixedPathBirthLabel n S B A Δ D steps (x ω) (p ω) a = some z →
        fullMixedPathBirthLabel n S B A Δ D steps (x ω) (p ω) b = some z → a = b then (1 : ℂ) else 0) * w ω) =
    ∑ code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)),
      (-1 : ℂ) ^ birthForestRank code * birthForestPathSum paths w
        (fun ω => fullMixedCommonIndexedPerformed n S B A Δ D steps (x ω) (p ω))
        (fun ω => fullMixedCommonIndexedValue n S B A Δ D steps encode (x ω) (p ω)) code := by
  have h := initial_birth_path_forest_expansion paths (fullMixedCommonBirthOrder M B steps)
    encode hencode (fun ω => fullMixedCommonInitialPrime (x ω))
    (fun ω => fullMixedCommonPathBirthLabel n S B A Δ D steps (x ω) (p ω)) w
    (fun ω hω => full_mixed_common_initial_injective (x ω) (hx ω hω))
  change _ = ∑ code, (-1 : ℂ) ^ birthForestRank code * birthForestPathSum paths w
    (fun ω => initialBirthIndexedPerformed (fullMixedCommonBirthOrder M B steps)
      (fullMixedCommonInitialPrime (x ω)) (fullMixedCommonPathBirthLabel n S B A Δ D steps (x ω) (p ω)))
    (fun ω => initialBirthIndexedValue (fullMixedCommonBirthOrder M B steps) encode
      (fullMixedCommonInitialPrime (x ω)) (fullMixedCommonPathBirthLabel n S B A Δ D steps (x ω) (p ω))) code
  rw [← h]
  apply sum_congr rfl
  intro ω _
  rw [full_mixed_common_initial_avoidance_iff, full_mixed_common_path_distinct_iff]
  split_ifs <;> rfl
end Full
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem marked_prime_peel_mul_invariant {G : Type*} [DecidableEq G]
    (groups : Finset G) (P : G → Finset ℕ) (q : ℝ) (V : G → ℝ) (t : G → ℕ)
    (g : G) (k : ℕ) (b f : ℕ → ℂ) (n : ℕ)
    (hb : ∀ p ∈ P g, p ∣ n → b (n / p) = b n) :
    markedPrimePeel groups P q V t g k (fun m => b m * f m) n =
      b n * markedPrimePeel groups P q V t g k f n := by
  classical
  unfold markedPrimePeel
  calc
    _ = (1 / (V g : ℂ)) * ∑ p ∈ P g, b n *
        (if p ∣ n then
          (markedDivisorWeight groups P q V (Function.update t g k) ((n / p : ℕ) : ℤ) : ℂ) *
            f (n / p) else 0) := by
      congr 1
      apply sum_congr rfl
      intro p hp
      by_cases hpn : p ∣ n
      · simp only [if_pos hpn]
        rw [hb p hp hpn]
        ring
      · simp only [if_neg hpn, mul_zero]
    _ = _ := by rw [← mul_sum]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem invariant_marked_coefficient_peel_error_energy
    {G : Type*} [DecidableEq G] (groups : Finset G) (P : G → Finset ℕ)
    {q v : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hv : 0 < v)
    (V : G → ℝ) (t : G → ℕ) (T : ℕ)
    (hV : ∀ g ∈ groups, v ≤ V g) (ht : ∀ g ∈ groups, t g ≤ T)
    (hprime : ∀ g ∈ groups, ∀ p ∈ P g, p.Prime)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (g : G) (hg : g ∈ groups) (k : ℕ) (htg : t g = k + 1)
    (Q : Finset ℕ) (hQ : P g ⊆ Q) (α β γ : ℕ → ℂ)
    {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hα : ∀ m, ‖α m‖ ≤ A) (hβ : ∀ p, ‖β p‖ ≤ B) (hγ : ∀ r, ‖γ r‖ ≤ C)
    (S : Finset ℕ) (N : ℕ) (hS : ∀ n ∈ S, 0 < n ∧ n ≤ N)
    (b : ℕ → ℂ) {H : ℝ} (hb : ∀ n ∈ S, ‖b n‖ ≤ H)
    (hinv : ∀ n ∈ S, ∀ p ∈ P g, p ∣ n → b (n / p) = b n) :
    (∑ n ∈ S, ‖(markedDivisorWeight groups P q V t (n : ℤ) : ℂ) *
        (b n * invariantTripleEndpoint Q α β γ n) -
      markedPrimePeel groups P q V t g k (fun m => b m * invariantTripleEndpoint Q α β γ m) n‖ ^ 2) ≤
      H ^ 2 * (((markedDivisorBound q v T) ^ groups.card * (1 + 2 * Real.log N / v)) ^ 2 *
        (((A * B * C) ^ 2 * (N : ℝ) * (1 + Real.log N) ^ 15) *
          ∑ p ∈ P g, 1 / (p : ℝ) ^ 2)) := by
  calc
    _ ≤ ∑ n ∈ S, H ^ 2 *
        ‖(markedDivisorWeight groups P q V t (n : ℤ) : ℂ) *
            invariantTripleEndpoint Q α β γ n -
          markedPrimePeel groups P q V t g k (invariantTripleEndpoint Q α β γ) n‖ ^ 2 := by
      apply sum_le_sum
      intro n hn
      rw [marked_prime_peel_mul_invariant groups P q V t g k b _ n (hinv n hn)]
      rw [show (markedDivisorWeight groups P q V t (n : ℤ) : ℂ) *
            (b n * invariantTripleEndpoint Q α β γ n) -
          b n * markedPrimePeel groups P q V t g k (invariantTripleEndpoint Q α β γ) n =
        b n * ((markedDivisorWeight groups P q V t (n : ℤ) : ℂ) *
            invariantTripleEndpoint Q α β γ n -
          markedPrimePeel groups P q V t g k (invariantTripleEndpoint Q α β γ) n) by ring]
      rw [norm_mul, mul_pow]
      exact mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ (norm_nonneg _) (hb n hn) 2) (sq_nonneg _)
    _ = H ^ 2 * ∑ n ∈ S,
        ‖(markedDivisorWeight groups P q V t (n : ℤ) : ℂ) *
            invariantTripleEndpoint Q α β γ n -
          markedPrimePeel groups P q V t g k (invariantTripleEndpoint Q α β γ) n‖ ^ 2 :=
      (mul_sum ..).symm
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (invariant_marked_prime_peel_error_energy groups P hq0 hq1 hv V t T hV ht hprime hdis
        g hg k htg Q hQ α β γ hA hB hC hα hβ hγ S N hS) (sq_nonneg H)
end Bounty
end
section
open Finset Filter Real
namespace Bounty
end Bounty
end
section
open Finset MeasureTheory
open scoped FourierTransform
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_additive_inverse_fourier (S : Finset ℕ) (a : ℕ → ℂ)
    {H : ℝ} (hH : 0 < H) (β : ℝ) :
    𝓕⁻ (localAdditiveSchwartz S a H hH) β =
      (H:ℂ) * 𝓕 localMellinKernelSchwartz (H*β) * localAdditivePolynomial S a β := by
  have hi (n : ℕ) : Integrable (fun v : ℝ => a n *
      (Complex.exp (((2*Real.pi*β*v:ℝ):ℂ)*Complex.I) * localMellinKernelSchwartz (((n:ℝ)-v)/H))) := by
    have hc : Continuous (fun v : ℝ => a n *
        (Complex.exp (((2*Real.pi*β*v:ℝ):ℂ)*Complex.I) * localMellinKernelSchwartz (((n:ℝ)-v)/H))) := by
      fun_prop
    apply hc.integrable_of_hasCompactSupport
    exact ((local_kernel_translate_compact (n:ℝ) hH).mul_left).mul_left
  have hform : 𝓕⁻ (localAdditiveSchwartz S a H hH) β =
      ∫ v : ℝ, ∑ n ∈ S, a n * (Complex.exp (((2*Real.pi*β*v:ℝ):ℂ)*Complex.I) *
        localMellinKernelSchwartz (((n:ℝ)-v)/H)) := by
    rw [SchwartzMap.fourierInv_coe, Real.fourierInv_eq']
    apply integral_congr_ae
    filter_upwards [] with v
    change Complex.exp (((2*Real.pi*inner ℝ v β:ℝ):ℂ)*Complex.I) *
      localAdditiveConvolution S a H v = _
    simp only [RCLike.inner_apply, starRingEnd_apply, star_trivial, localAdditiveConvolution, mul_sum]
    apply sum_congr rfl
    intro n hn
    have he : (2*Real.pi*(β*v):ℝ) = 2*Real.pi*β*v := by ring
    simp only [he]
    ring
  rw [hform, integral_finsetSum S (fun n _ => hi n)]
  simp_rw [integral_const_mul, local_kernel_translate_inverse_fourier _ _ hH]
  rw [localAdditivePolynomial, mul_sum]
  apply sum_congr rfl
  intro n hn
  push_cast
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_fourier_energy_le_convolution (S : Finset ℕ) (a : ℕ → ℂ)
    {H : ℝ} (hH : 0 < H) :
    (∫ β in {β : ℝ | |β| ≤ 1/H}, ‖localAdditivePolynomial S a β‖^2) ≤
      (4 / H^2) * ∫ v : ℝ, ‖localAdditiveConvolution S a H v‖^2 := by
  let f := localAdditiveSchwartz S a H hH
  have hsq : Integrable (fun β : ℝ => ‖𝓕⁻ f β‖^2) :=
    (memLp_two_iff_integrable_sq_norm (𝓕⁻ f).continuous.aestronglyMeasurable).mp ((𝓕⁻ f).memLp 2)
  have hpoint (β : ℝ) (hβ : |β| ≤ 1/H) :
      ‖localAdditivePolynomial S a β‖^2 ≤ (4/H^2)*‖𝓕⁻ f β‖^2 := by
    have hb : |H*β| ≤ 1 := by
      rw [abs_mul, abs_of_pos hH]
      exact (mul_le_mul_of_nonneg_left hβ hH.le).trans_eq (by field_simp)
    have hk := local_mellin_kernel_fourier_lower hb
    have hn : ‖𝓕⁻ f β‖ = H * ‖𝓕 localMellinKernelSchwartz (H*β)‖ *
        ‖localAdditivePolynomial S a β‖ := by
      rw [local_additive_inverse_fourier S a hH β, norm_mul, norm_mul,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hH]
    have hmul : H * ‖localAdditivePolynomial S a β‖ ≤ 2*‖𝓕⁻ f β‖ := by
      rw [hn]
      nlinarith [mul_nonneg hH.le (norm_nonneg (localAdditivePolynomial S a β)),
        mul_nonneg (show 0 ≤ 2*‖𝓕 localMellinKernelSchwartz (H*β)‖-1 by linarith)
          (mul_nonneg hH.le (norm_nonneg (localAdditivePolynomial S a β)))]
    have hs := pow_le_pow_left₀ (mul_nonneg hH.le (norm_nonneg _)) hmul 2
    rw [mul_pow, mul_pow] at hs
    rw [div_mul_eq_mul_div]
    apply (le_div_iff₀ (sq_pos_of_pos hH)).mpr
    nlinarith
  have hset : MeasurableSet {β : ℝ | |β| ≤ 1/H} :=
    (isClosed_le continuous_abs continuous_const).measurableSet
  have hp : (∫ β in {β : ℝ | |β| ≤ 1/H}, ‖localAdditivePolynomial S a β‖^2) ≤
      (4/H^2) * ∫ β : ℝ, ‖𝓕⁻ f β‖^2 := by
    calc
      _ ≤ ∫ β in {β : ℝ | |β| ≤ 1/H}, (4/H^2)*‖𝓕⁻ f β‖^2 := by
        apply integral_mono_of_nonneg (Filter.Eventually.of_forall (fun β => sq_nonneg _))
          ((hsq.const_mul _).integrableOn)
        filter_upwards [ae_restrict_mem hset] with β hβ
        exact hpoint β hβ
      _ = (4/H^2)*∫ β in {β : ℝ | |β| ≤ 1/H}, ‖𝓕⁻ f β‖^2 := integral_const_mul _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left (setIntegral_le_integral hsq
        (Filter.Eventually.of_forall (fun β => sq_nonneg _))) (by positivity)
  have hpl := SchwartzMap.integral_norm_sq_fourier (𝓕⁻ f)
  rw [FourierTransform.fourier_fourierInv_eq] at hpl
  exact hp.trans_eq (by rw [← hpl]; rfl)
end Bounty
end
section
open Finset Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_window_smooth_nat_support {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ)
    (u : ℕ) (hu : typeIIWindowSmooth δ ((u : ℝ)/x) ≠ 0) :
    u ∈ arithmeticProductWindow 1 x := by
  have hh := typeII_window_smooth_support hδ hu
  apply (mem_arithmeticProductWindow_iff one_ne_zero x).mpr
  simpa only [one_mul] using
    And.intro ((lt_div_iff₀ hx).mp hh.1) (((div_lt_iff₀ hx).mp hh.2).le)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_smooth_sum_restrict {x δ : ℝ} (hx : 0 < x) (hδ : 0 < δ)
    (S : Finset ℕ) (hS : arithmeticProductWindow 1 x ⊆ S) (a G : ℕ → ℂ) :
    (∑ u ∈ S, a u * (typeIIWindowSmooth δ ((u : ℝ)/x) : ℂ) * G u) =
      ∑ u ∈ arithmeticProductWindow 1 x,
        a u * (typeIIWindowSmooth δ ((u : ℝ)/x) : ℂ) * G u := by
  symm
  apply sum_subset hS
  intro u hu hnot
  have hz : typeIIWindowSmooth δ ((u : ℝ)/x) = 0 := by
    by_contra hn
    exact hnot (typeII_window_smooth_nat_support hx hδ u hn)
  simp only [hz, Complex.ofReal_zero, mul_zero, zero_mul]
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSmallBigBigAverage
    {S G : Type*} [Fintype G] [DecidableEq G]
    {Ps : S → Finset ℕ} {P Z : G → Type*} {J ell : ℕ} {M : G → ℕ} {B : ℕ}
    (F : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P Z M B) → ℂ)
    (s : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P Z M B)) : ℂ :=
  fullActiveAverage (fun x => F (s.1, x)) s.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_big_average_self_adjoint
    {S G : Type*} [Fintype S] [DecidableEq S] [Fintype G] [DecidableEq G]
    {Ps : S → Finset ℕ} [∀ p : PhysicalPrime Ps, NeZero p.2.val]
    {P Z : G → Type*} [∀ g, Fintype (P g)] [∀ g, Fintype (Z g)]
    {J ell : ℕ} {M : G → ℕ} {B : ℕ}
    (Vs : S → ℝ) (μ : ∀ g, P g → ℝ) (ν : ∀ g, Z g → ℝ)
    (f h : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P Z M B) → ℂ) :
    (∑ s, (physicalSmallBigMeasure Vs (productMemoryWeight μ ν) s : ℂ) *
      (starRingEnd ℂ) (f s) * physicalSmallBigBigAverage h s) =
      ∑ s, (physicalSmallBigMeasure Vs (productMemoryWeight μ ν) s : ℂ) *
        (starRingEnd ℂ) (physicalSmallBigBigAverage f s) * h s := by
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro s _
  by_cases hs : physicalResidueMarksValid s.1 s.2
  · simpa only [physicalSmallBigMeasure, hs, if_true, physicalSmallBigBigAverage,
      Complex.ofReal_mul, mul_sum, mul_assoc] using
      congrArg (fun z : ℂ => (physicalStateMass Vs J ell : ℂ) * z)
        (fullActiveAverage_self_adjoint μ ν (fun x => f (s, x)) (fun x => h (s, x)))
  · simp only [physicalSmallBigMeasure, hs, if_false, Complex.ofReal_zero,
      zero_mul, sum_const_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_condition_big_average
    {S G : Type*} [Fintype S] [DecidableEq S] [Fintype G] [DecidableEq G]
    {Ps : S → Finset ℕ} {P Z : G → Type*} {J ell : ℕ} {M : G → ℕ} {B : ℕ}
    (Vs : S → ℝ) (q : ℝ)
    (f : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P Z M B) → ℂ)
    (d : PhysicalSharedLists Ps J) (x) (r : PhysicalResidues Ps) :
    physicalSmallBigCondition Vs q (physicalSmallBigBigAverage f) d x r =
      fullActiveAverage (fun y => physicalSmallBigCondition Vs q f d y r) x := by
  exact physical_small_condition_full_active_average Vs q r d (fun y L => f ((r, L), y)) x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_gate_big_average
    {S G : Type*} [Fintype G] [DecidableEq G]
    {Ps : S → Finset ℕ} {P Z : G → Type*} {J ell : ℕ} {M : G → ℕ} {B : ℕ}
    (gate f : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P Z M B) → ℂ)
    (hg : ∀ s (τ : FullActiveSlotPermutations M),
      gate (s.1, fullActivePermutation τ s.2) = gate s)
    (s : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P Z M B)) :
    gate s * physicalSmallBigBigAverage f s =
      physicalSmallBigBigAverage (fun y => gate y * f y) s := by
  simp only [physicalSmallBigBigAverage, fullActiveAverage, hg, mul_sum]
  apply sum_congr rfl
  intro τ _
  ring
section
variable
  {S G : Type*}
  {Ps : S → Finset ℕ}
  {P Z : G → Type*}
  {J ell B : ℕ}
  {M : G → ℕ}
include S G Ps P Z J ell B M
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_mixed_big_active_injective_permutation
    (s : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P Z M B))
    (τ : FullActiveSlotPermutations M) :
    CleanMixedBigActiveInjective (s.1, fullActivePermutation τ s.2) ↔
      CleanMixedBigActiveInjective s := by
  constructor
  · intro h g a b hab
    have he := h g (a₁ := (τ g).symm a) (a₂ := (τ g).symm b)
    have he' : (τ g).symm a = (τ g).symm b := he (by
      change (s.2 g).1 (τ g ((τ g).symm a)) = (s.2 g).1 (τ g ((τ g).symm b))
      simpa only [Equiv.apply_symm_apply] using hab)
    exact (τ g).symm.injective he'
  · intro h g
    exact (h g).comp (τ g).injective
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_mixed_source_gate_big_permutation
    (s : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P Z M B))
    (τ : FullActiveSlotPermutations M) :
    cleanMixedSourceGate (s.1, fullActivePermutation τ s.2) = cleanMixedSourceGate s := by
  simp only [cleanMixedSourceGate, clean_mixed_big_active_injective_permutation]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_mixed_target_gate_big_permutation
     (Fs : ∀ s, Finset (Ps s))
    (s : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P Z M B))
    (τ : FullActiveSlotPermutations M) :
    cleanMixedTargetGate Fs (s.1, fullActivePermutation τ s.2) = cleanMixedTargetGate Fs s := by
  simp only [cleanMixedTargetGate, clean_mixed_big_active_injective_permutation]
end
end Bounty
end
section
open MeasureTheory
open scoped FourierTransform
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def localMellinTransform (h : ℝ) (g : ℝ → ℂ) (u : ℝ) : ℂ :=
  (Real.exp (-u) : ℂ) * ∫ t : ℝ, Complex.exp (((-t*u:ℝ):ℂ)*Complex.I) *
    𝓕 localMellinKernelSchwartz (Real.exp (-u)*(h*t)/(2*Real.pi)) * g t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_mellin_amplitude_joint_continuous (j : ℕ) :
    Continuous (Function.uncurry (localMellinAmplitude j)) := by
  have hr := (typeII_smooth_rho_contDiff 2).continuous
  have hK := (𝓕 localMellinKernelSchwartz).continuous
  have hw : Continuous (fun p : ℝ × ℝ => (1+p.1^2)^((j:ℝ)/4)) :=
    (by fun_prop : Continuous (fun p : ℝ × ℝ => 1+p.1^2)).rpow_const
      (fun p => Or.inl (by positivity))
  unfold localMellinAmplitude Function.uncurry
  fun_prop
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_mellin_amplitude_weight_cancel (j : ℕ) (h t u : ℝ) :
    localMellinAmplitude (4*j) (h*t) u * (mellinDecayWeight j h t : ℂ) =
      ((typeIISmoothRho 2 u * Real.exp (-u) : ℝ) : ℂ) *
        𝓕 localMellinKernelSchwartz (Real.exp (-u)*(h*t)/(2*Real.pi)) := by
  have he : (((4*j:ℕ):ℝ)/4) = (j:ℝ) := by push_cast; ring
  simp only [localMellinAmplitude, he, Real.rpow_natCast, mellinDecayWeight,
    Complex.ofReal_inv]
  rw [mul_assoc, mul_inv_cancel₀ (by exact_mod_cast (ne_of_gt (pow_pos (by positivity : 0 < 1+(h*t)^2) j))), mul_one]
end Bounty
end
end
