import Conjectures.Erdos.P1057.Part045

universe u uA uE uF uG uJ uK uP uX uY v w z

section
section
open Finset Classical
namespace Bounty
section
variable {S G : Type*} [Fintype S] [DecidableEq S] [Fintype G] [DecidableEq G]
  {Ps : S → Finset ℕ} [∀ p : PhysicalPrime Ps, NeZero p.2.val]
  {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
  {J ell : ℕ} {M : G → ℕ} (shared : ∀ g, Finset (Fin (M g))) (B : ℕ)
  (Δ D : PhysicalSharedLists Ps J → SharedActiveLabels P shared → G → ℤ)
  (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
  (kbig : SharedActiveLabels P shared → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [DecidableEq S] [∀ p : PhysicalPrime Ps, NeZero p.2.val] [∀ g p, NeZero (n g p)] in
theorem physical_small_big_storage_prefix_eq
    (F : PhysicalSharedLists Ps J →
      ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B → PhysicalResidues Ps → ℂ)
    (d : PhysicalSharedLists Ps J)
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (r : PhysicalResidues Ps) :
    physicalSmallBigPrefixAction (PhysicalSmallBigFullEvent n shared B Δ D)
      (physicalSmallBigFullTarget n shared B Δ D)
      (physicalSmallBigFullCoefficient n shared B Δ D μ ρ V (physicalSmallBigStoragePhase n shared B Δ D))
      (fun y => kbig (productActiveMemorySplit shared B y).1) F d x r =
    fullActiveStorageExternal (A := fun _ => Unit) n shared B (fun c _ => Δ d c) (fun c _ => D d c) (fun _ _ => 1)
      μ ρ V (fun c _ => physicalResidueTranslationEquiv (P := Ps) (kbig c * (physicalSharedProduct d : ℕ)))
      (F d) x r := by
  rw [physical_small_big_full_prefix_eq, full_active_storage_aimeBeyond_eq_sum]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [DecidableEq S] [∀ p : PhysicalPrime Ps, NeZero p.2.val] [∀ g p, NeZero (n g p)] in
theorem physical_small_big_reverse_prefix_eq
    (F : PhysicalSharedLists Ps J →
      ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B → PhysicalResidues Ps → ℂ)
    (d : PhysicalSharedLists Ps J)
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (r : PhysicalResidues Ps) :
    physicalSmallBigPrefixAction (PhysicalSmallBigFullEvent n shared B (fun d c g => -Δ d c g) D)
      (physicalSmallBigFullTarget n shared B (fun d c g => -Δ d c g) D)
      (physicalSmallBigFullCoefficient n shared B (fun d c g => -Δ d c g) D μ ρ V
        (physicalSmallBigReversePhase n shared B Δ D V))
      (fun y => -kbig (productActiveMemorySplit shared B y).1) F d x r =
    fullActiveReversePromotionExternal (A := fun _ => Unit) n shared B (fun c _ => Δ d c) (fun c _ => D d c) (fun _ _ => 1)
      μ ρ V (fun c _ => physicalResidueTranslationEquiv (P := Ps) (kbig c * (physicalSharedProduct d : ℕ)))
      (F d) x r := by
  rw [physical_small_big_full_prefix_eq n shared B (fun d c g => -Δ d c g) D μ ρ V
    (fun c => -kbig c) (physicalSmallBigReversePhase n shared B Δ D V) F d x r,
    full_active_reverse_promotion_aimeBeyond_eq_sum]
  have he : (fun c (_ : Unit) => physicalResidueTranslationEquiv (P := Ps)
      (-kbig c * (physicalSharedProduct d : ℕ))) =
      (fun c (_ : Unit) => (physicalResidueTranslationEquiv (P := Ps)
        (kbig c * (physicalSharedProduct d : ℕ))).symm) := by
    funext c u
    apply Equiv.ext
    intro r
    change physicalTranslateResidues r (-kbig c * (physicalSharedProduct d : ℕ)) =
      physicalTranslateResidues r (-(kbig c * (physicalSharedProduct d : ℕ)))
    rw [neg_mul]
  rw [he]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_storage_pairing
    (Vs : S → ℝ) (hVs : ∀ s, 0 < Vs s) (q : ℝ)
    (aux : PhysicalAuxLabels Ps (fun _ => (∅ : Finset (Fin J)))) (hV : ∀ g, V g ≠ 0)
    (u F : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) → ℂ)
    (hu : ∀ s, ProductMemorySymmetric (fun x => u (s,x)))
    (hF : ∀ s, ProductMemorySymmetric (fun x => F (s,x))) :
    (∑ s, (physicalSmallBigMeasure Vs (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g))) s : ℂ) *
      u s * physicalSmallBigStorageAction n shared B Δ D μ ρ V kbig Vs q aux F s) =
    ∑ s, (physicalSmallBigMeasure Vs (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g))) s : ℂ) *
      physicalSmallBigReverseAction n shared B Δ D μ ρ V kbig Vs q aux u s * F s := by
  apply physical_small_big_transpose_of_prefix_pairing Vs hVs q
    (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g))) aux
  intro d
  simp_rw [physical_small_big_storage_prefix_eq, physical_small_big_reverse_prefix_eq]
  exact full_active_storage_aimeBeyond_pairing (A := fun _ => Unit) n shared B (fun c _ => Δ d c) (fun c _ => D d c)
    (fun _ _ => 1) μ ρ V
    (fun c _ => physicalResidueTranslationEquiv (P := Ps) (kbig c * (physicalSharedProduct d : ℕ)))
    hV (physicalSmallBigCondition Vs q u d) (physicalSmallBigCondition Vs q F d)
    (fun r => physical_small_big_condition_memory_symmetric Vs q u hu d r)
    (fun r => physical_small_big_condition_memory_symmetric Vs q F hF d r)
end
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section
variable {S X : Type*} [Fintype S]
  {P : S → Finset ℕ} {J ell : ℕ} (V : S → ℝ) (q : ℝ)
  (E : PhysicalSharedLists P J → X → Type*) [∀ d x, Fintype (E d x)]
  (target : ∀ d x, E d x → X)
  (a : PhysicalResidues P → ∀ d x, E d x → ℝ) (k : X → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_phased_add
    (Φ Ψ : ∀ s : PhysicalSmallBigState P J ell X, PhysicalSmallBigEvent E s → ℂ)
    (F : PhysicalSmallBigState P J ell X → ℂ) :
    physicalSmallBigPhasedAction V q E target a k (fun s e => Φ s e + Ψ s e) F =
      physicalSmallBigPhasedAction V q E target a k Φ F +
        physicalSmallBigPhasedAction V q E target a k Ψ F := by
  funext s
  simp only [physicalSmallBigPhasedAction, mul_add, add_mul, sum_add_distrib,
    Pi.add_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_masked_norm_le_positive
    (hV : ∀ s, 0 < V s) (ha : ∀ r d x e, 0 ≤ a r d x e)
    (Q : ∀ s : PhysicalSmallBigState P J ell X, PhysicalSmallBigEvent E s → Prop)
    (Φ : ∀ s : PhysicalSmallBigState P J ell X, PhysicalSmallBigEvent E s → ℂ)
    (hΦ : ∀ s e, ‖Φ s e‖ ≤ 1)
    (F : PhysicalSmallBigState P J ell X → ℂ)
    (s : PhysicalSmallBigState P J ell X) :
    ‖physicalSmallBigPhasedAction V q E target a k
      (fun y e => if Q y e then Φ y e else 0) F s‖ ≤
    (physicalSmallBigPhasedAction V q E target a k
      (fun y e => if Q y e then 1 else 0) (complexNormEnvelope F) s).re := by
  unfold physicalSmallBigPhasedAction complexNormEnvelope
  exact finite_masked_event_norm_le_positive_re
    (physicalSmallBigPositiveWeight V q E a k s)
    (physical_small_big_positive_weight_nonneg V hV q E a ha k s)
    (Q s) (Φ s) (fun e => F (physicalSmallBigTarget E target k s e)) (hΦ s)
end
section
variable {S G : Type*} [Fintype S] [Fintype G] [dG : DecidableEq G]
  {Ps : S → Finset ℕ} {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : G → ℕ}
  (shared : ∀ g, Finset (Fin (M g))) (B : ℕ)
  (Δ D : PhysicalSharedLists Ps J → SharedActiveLabels P shared → G → ℤ)
  (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
  (kbig : SharedActiveLabels P shared → ℤ) (Vs : S → ℝ) (q : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_full_dirty_positive_split
    (F : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) → ℂ) :
    physicalSmallBigFullPhasedAction n shared B Δ D μ ρ V kbig Vs q
      (fun _ e => if ¬ (∀ g, (e.2.2 g).1 = ∅ ∧ (e.2.2 g).2.1 = ∅) then 1 else 0) F =
    physicalSmallBigFullPhasedAction n shared B Δ D μ ρ V kbig Vs q
      (fun _ e => if ∃ g, (e.2.2 g).2.1.Nonempty then 1 else 0) F +
    physicalSmallBigFullPhasedAction n shared B Δ D μ ρ V kbig Vs q
      (fun _ e => if (∀ g, (e.2.2 g).2.1 = ∅) ∧ (∃ g, (e.2.2 g).1.Nonempty)
        then 1 else 0) F := by
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  unfold physicalSmallBigFullPhasedAction
  rw [← physical_small_big_phased_add]
  congr 1
  funext s e
  have h := finite_dirty_indicator (fun g => (e.2.2 g).1 = ∅) (fun g => (e.2.2 g).2.1 = ∅)
  simp only [Finset.nonempty_iff_ne_empty]
  convert h using 1 <;> split_ifs <;> rfl
end
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_average_uniform
    {S X : Type*} [Fintype S] [dS : DecidableEq S]
    {Ps : S → Finset ℕ} {J ell : ℕ}
    (fi : Fintype (PhysicalPermutations S J ell))
    (f : PhysicalSmallBigState Ps J ell X → ℂ) (s : PhysicalSmallBigState Ps J ell X) :
    physicalSmallBigAverage f s =
      ∑ σ ∈ fi.elems,
        ((1 / (@Fintype.card (PhysicalPermutations S J ell) fi : ℝ) : ℝ) : ℂ) *
          f (physicalSmallBigPermutation σ s) := by
  cases Subsingleton.elim dS (Classical.typeDecidableEq S)
  let canon : Fintype (PhysicalPermutations S J ell) := Pi.instFintype
  rw [Subsingleton.elim fi canon]
  simp only [physicalSmallBigAverage, one_div, Complex.ofReal_inv,
    Complex.ofReal_natCast, mul_sum]
  rfl
section
variable {S G : Type*} [Fintype S] [Fintype G] [dG : DecidableEq G]
  {Ps : S → Finset ℕ} {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : G → ℕ}
  (shared : ∀ g, Finset (Fin (M g))) (B : ℕ)
  (Δ D : PhysicalSharedLists Ps J → SharedActiveLabels P shared → G → ℤ)
  (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
  (kbig : SharedActiveLabels P shared → ℤ) (Vs : S → ℝ) (q : ℝ)
  (Φ : ∀ s : PhysicalSmallBigState Ps J ell
    (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B),
    PhysicalSmallBigEvent (PhysicalSmallBigFullEvent n shared B Δ D) s → ℂ)
  (F : PhysicalSmallBigState Ps J ell
    (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) → ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_full_phased_zero_above_cap
    (s : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B))
    (hs : ¬ productTotalMemory s.2 ≤ B) :
    physicalSmallBigFullPhasedAction n shared B Δ D μ ρ V kbig Vs q Φ F s = 0 := by
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  unfold physicalSmallBigFullPhasedAction physicalSmallBigPhasedAction
  apply sum_eq_zero
  intro e _
  simp only [physicalSmallBigPositiveWeight, physicalSmallBigFullWeight,
    fullActiveEdgeEventWeight, unrestrictedJointCutoffEventWeight,
    productActiveMemorySplit_total_memory, hs, false_and, if_false,
    mul_zero, ite_self, Complex.ofReal_zero, zero_mul]
end
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section
variable {S G : Type*} [Fintype S] [Fintype G] [DecidableEq G]
  {Ps : S → Finset ℕ} {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : G → ℕ}
  (shared : ∀ g, Finset (Fin (M g))) (B : ℕ)
  (Δ D : PhysicalSharedLists Ps J → SharedActiveLabels P shared → G → ℤ)
  (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
  (kbig : SharedActiveLabels P shared → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSmallBigCleanInitialPhase
    (initial : ∀ g, Finset (P g))
    (Ψ : ∀ d x, PhysicalResidues Ps → PhysicalSmallBigFullEvent n shared B Δ D d x → ℂ)
    (d : PhysicalSharedLists Ps J)
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (r : PhysicalResidues Ps) (e : PhysicalSmallBigFullEvent n shared B Δ D d x) : ℂ :=
  if (∀ g, (e.2 g).1 = ∅ ∧ (e.2 g).2.1 = ∅) ∧
      (∀ g i, (e.2 g).2.2.2 i ∉ initial g) then Ψ d x r e else 0
variable [dS : DecidableEq S] [∀ p : PhysicalPrime Ps, NeZero p.2.val]
  [∀ g p, NeZero (n g p)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_clean_initial_pairing
    (Vs : S → ℝ) (hVs : ∀ s, 0 < Vs s) (q : ℝ)
    (W : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B → ℝ)
    (aux : PhysicalAuxLabels Ps (fun _ => (∅ : Finset (Fin J))))
    (initial : ∀ g, Finset (P g))
    (Ψ : ∀ d x, PhysicalResidues Ps → PhysicalSmallBigFullEvent n shared B Δ D d x → ℂ)
    (sourceGate targetGate u F : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) → ℂ) :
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
  cases Subsingleton.elim dS (Classical.typeDecidableEq S)
  have h := physical_small_big_gated_pairing Vs hVs q W aux
    (PhysicalSmallBigFullEvent n shared B Δ D) (physicalSmallBigFullTarget n shared B Δ D)
    (physicalSmallBigFullWeight n shared B Δ D μ ρ V)
    (fun r d x e => physicalSmallBigCleanInitialPhase n shared B Δ D initial Ψ d x r e)
    (fun x => kbig (productActiveMemorySplit shared B x).1) sourceGate targetGate u F
  change _ = ∑ d, ∑ r, ∑ x, (W x : ℂ) *
    (starRingEnd ℂ) (physicalSmallBigCondition Vs q (fun s => sourceGate s * u s) d x r) *
    physicalSmallBigPrefixAction (PhysicalSmallBigFullEvent n shared B Δ D)
      (physicalSmallBigFullTarget n shared B Δ D)
      (physicalSmallBigFullCoefficient n shared B Δ D μ ρ V
        (physicalSmallBigCleanInitialPhase n shared B Δ D initial Ψ))
      (fun x => kbig (productActiveMemorySplit shared B x).1)
      (physicalSmallBigCondition Vs q (fun s => targetGate s * F s)) d x r at h
  simp_rw [physical_small_big_full_prefix_eq] at h
  exact h
end
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_energy_enlarge (E₀ N₀ E N M H : Finset ℕ)
    (η : ℕ → ℕ → ℝ) (α aH : ℕ → ℂ) (hE : E₀⊆E) (hN : N₀⊆N)
    (hη : ∀ e∈E, ∀ n∈N, 0≤η e n) :
    (∑ e∈E₀, ∑ n∈N₀, η e n*‖typeIIInnerSum M H α aH e n‖^2) ≤
      ∑ e∈E, ∑ n∈N, η e n*‖typeIIInnerSum M H α aH e n‖^2 := by
  calc
    _ ≤ ∑ e∈E₀, ∑ n∈N, η e n*‖typeIIInnerSum M H α aH e n‖^2 := by
      apply sum_le_sum
      intro e he
      exact sum_le_sum_of_subset_of_nonneg hN (fun n hn _ =>
        mul_nonneg (hη e (hE he) n hn) (sq_nonneg _))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg hE (fun e he _ =>
      sum_nonneg (fun n hn => mul_nonneg (hη e he n hn) (sq_nonneg _)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_cauchy_enlarged_majorant (E₀ N₀ E N M H : Finset ℕ)
    (aE β α aH : ℕ → ℂ) (η : ℕ → ℕ → ℝ) (hEE : E₀⊆E) (hNN : N₀⊆N)
    (hE : ∀ e∈E, 0<e) (hη : ∀ e∈E, ∀ n∈N, 0≤η e n)
    (hη₀ : ∀ e∈E₀, ∀ n∈N₀, 1≤η e n) :
    ‖∑ e∈E₀, ∑ n∈N₀, aE e*β n*typeIIInnerSum M H α aH e n‖^2 ≤
      ((∑ e∈E₀, ‖aE e‖^2)*(∑ n∈N₀, ‖β n‖^2))*
        (typeIIDiagonalEnergy E N M H η α aH+typeIIOffDiagonalEnergy E N M H η α aH) := by
  rw [← typeII_energy_split E N M H η α aH hE]
  exact (typeII_cauchy_majorant E₀ N₀ M H aE β α aH η hη₀).trans
    (mul_le_mul_of_nonneg_left (typeII_energy_enlarge E₀ N₀ E N M H η α aH hEE hNN hη)
      (by positivity))
end Bounty
end
section
open Finset
open scoped ComplexConjugate
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev TypeIIOffIndex := (ℕ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev TypeIIShiftIndex := (ℤ × ℕ) × ((ℕ × ℕ) × (ℕ × ℕ))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIIOffDiagonalSupport (E N M H : Finset ℕ) : Finset TypeIIOffIndex :=
  ((E ×ˢ N) ×ˢ ((M ×ˢ H) ×ˢ (M ×ˢ H))).filter (fun x =>
    x.2.1.1 ≠ x.2.2.1 ∧ x.2.1.1 * x.1.2 = 2 * x.1.1 * x.2.1.2 + 1 ∧
      x.2.2.1 * x.1.2 = 2 * x.1.1 * x.2.2.2 + 1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIIOffCoefficient (α aH : ℕ → ℂ) (v w : ℕ × ℕ) : ℝ :=
  (α v.1 * conj (α w.1) * aH v.2 * conj (aH w.2)).re
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def typeIIShiftMap (x : TypeIIOffIndex) : TypeIIShiftIndex :=
  (((x.2.1.1 : ℤ) * x.2.2.2 - (x.2.2.1 : ℤ) * x.2.1.2, x.2.2.1 * x.2.1.2), x.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def typeIIRecoveredE (y : TypeIIShiftIndex) : ℤ :=
  ((y.2.2.1 : ℤ) - y.2.1.1) / (2 * y.1.1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def typeIIRecoveredN (y : TypeIIShiftIndex) : ℤ :=
  (2 * typeIIRecoveredE y * y.2.1.2 + 1) / y.2.1.1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def typeIIRecoveredIndex (y : TypeIIShiftIndex) : TypeIIOffIndex :=
  ((typeIIRecoveredE y |>.toNat, typeIIRecoveredN y |>.toNat), y.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIIShiftWeight (η : ℕ → ℕ → ℝ) (α aH : ℕ → ℂ)
    (y : TypeIIShiftIndex) : ℝ :=
  η (typeIIRecoveredE y).toNat (typeIIRecoveredN y).toNat * typeIIOffCoefficient α aH y.2.1 y.2.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_typeII_off_diagonal_support {E N M H : Finset ℕ} {x : TypeIIOffIndex} :
    x ∈ typeIIOffDiagonalSupport E N M H ↔
      x.1.1 ∈ E ∧ x.1.2 ∈ N ∧ x.2.1.1 ∈ M ∧ x.2.1.2 ∈ H ∧
      x.2.2.1 ∈ M ∧ x.2.2.2 ∈ H ∧ x.2.1.1 ≠ x.2.2.1 ∧
      x.2.1.1 * x.1.2 = 2 * x.1.1 * x.2.1.2 + 1 ∧
      x.2.2.1 * x.1.2 = 2 * x.1.1 * x.2.2.2 + 1 := by
  simp only [typeIIOffDiagonalSupport, mem_filter, mem_product]
  tauto
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_off_support_positive {E N M H : Finset ℕ} {x : TypeIIOffIndex}
    (hx : x ∈ typeIIOffDiagonalSupport E N M H) :
    0 < x.1.1 ∧ 0 < x.1.2 ∧ 0 < x.2.1.1 ∧ 0 < x.2.2.1 := by
  obtain ⟨he, hn, hm, hh, hm', hh', hne, hfirst, hsecond⟩ := mem_typeII_off_diagonal_support.mp hx
  have hn0 : x.1.2 ≠ 0 := by intro hz; simp [hz] at hfirst
  have hm0 : x.2.1.1 ≠ 0 := by intro hz; simp [hz] at hfirst
  have hm'0 : x.2.2.1 ≠ 0 := by intro hz; simp [hz] at hsecond
  refine ⟨?_, Nat.pos_of_ne_zero hn0, Nat.pos_of_ne_zero hm0, Nat.pos_of_ne_zero hm'0⟩
  by_contra h
  have he0 : x.1.1 = 0 := by omega
  simp only [he0, mul_zero, zero_mul, zero_add] at hfirst hsecond
  have hm1 := Nat.eq_one_of_mul_eq_one_right hfirst
  have hm'1 := Nat.eq_one_of_mul_eq_one_right hsecond
  exact hne (hm1.trans hm'1.symm)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_off_diagonal_energy_eq_support (E N M H : Finset ℕ)
    (η : ℕ → ℕ → ℝ) (α aH : ℕ → ℂ) :
    typeIIOffDiagonalEnergy E N M H η α aH =
      ∑ x ∈ typeIIOffDiagonalSupport E N M H,
        η x.1.1 x.1.2 * typeIIOffCoefficient α aH x.2.1 x.2.2 := by
  classical
  unfold typeIIOffDiagonalEnergy typeIIOffDiagonalSupport
  simp only [sum_filter, sum_product, mul_sum]
  apply sum_congr rfl
  intro e he
  apply sum_congr rfl
  intro n hn
  apply sum_congr rfl
  intro m hm
  apply sum_congr rfl
  intro h hh
  apply sum_congr rfl
  intro m' hm'
  apply sum_congr rfl
  intro h' hh'
  by_cases hoff : m ≠ m'
  · by_cases hfirst : m * n = 2 * e * h + 1
    · by_cases hsecond : m' * n = 2 * e * h' + 1
      · simp [hoff, hfirst, hsecond, typeIIEquationTerm, typeIIOffCoefficient,
          map_mul, mul_assoc, mul_left_comm, mul_comm]
      · simp [hoff, hfirst, hsecond, typeIIEquationTerm]
    · simp [hoff, hfirst, typeIIEquationTerm]
  · simp [hoff]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_recovered_quotients {E N M H : Finset ℕ} {x : TypeIIOffIndex}
    (hx : x ∈ typeIIOffDiagonalSupport E N M H) :
    typeIIRecoveredE (typeIIShiftMap x) = (x.1.1 : ℤ) ∧
      typeIIRecoveredN (typeIIShiftMap x) = (x.1.2 : ℤ) := by
  obtain ⟨he, hn, hm, hh, hm', hh', hne, hfirst, hsecond⟩ := mem_typeII_off_diagonal_support.mp hx
  have hpos := typeII_off_support_positive hx
  obtain ⟨k, hk, huniq⟩ := typeII_determinant_unique_nat hfirst hsecond hne
  have heq : typeIIRecoveredE (typeIIShiftMap x) = (x.1.1 : ℤ) := by
    unfold typeIIRecoveredE typeIIShiftMap
    dsimp
    rw [hk.2.2.2]
    exact typeII_determinant_e_quotient hk.1 hk.2.1
  have hnq : typeIIRecoveredN (typeIIShiftMap x) = (x.1.2 : ℤ) := by
    unfold typeIIRecoveredN
    rw [heq]
    exact typeII_determinant_n_quotient (by exact_mod_cast hpos.2.2.1.ne') (by exact_mod_cast hfirst)
  exact ⟨heq, hnq⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_recovered_shift_map {E N M H : Finset ℕ} {x : TypeIIOffIndex}
    (hx : x ∈ typeIIOffDiagonalSupport E N M H) :
    typeIIRecoveredIndex (typeIIShiftMap x) = x := by
  obtain ⟨heq, hnq⟩ := typeII_recovered_quotients hx
  apply Prod.ext
  · apply Prod.ext <;> simp [typeIIRecoveredIndex, heq, hnq]
  · rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_shift_map_injective (E N M H : Finset ℕ) :
    Set.InjOn typeIIShiftMap (typeIIOffDiagonalSupport E N M H) := by
  intro x hx y hy hxy
  calc
    x = typeIIRecoveredIndex (typeIIShiftMap x) := (typeII_recovered_shift_map hx).symm
    _ = typeIIRecoveredIndex (typeIIShiftMap y) := congrArg typeIIRecoveredIndex hxy
    _ = y := typeII_recovered_shift_map hy
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_shift_weight_map {E N M H : Finset ℕ} {x : TypeIIOffIndex}
    (hx : x ∈ typeIIOffDiagonalSupport E N M H) (η : ℕ → ℕ → ℝ) (α aH : ℕ → ℂ) :
    typeIIShiftWeight η α aH (typeIIShiftMap x) =
      η x.1.1 x.1.2 * typeIIOffCoefficient α aH x.2.1 x.2.2 := by
  have hr := congrArg Prod.fst (typeII_recovered_shift_map hx)
  have he := congrArg (fun z : ℕ × ℕ => z.1) hr
  have hn := congrArg (fun z : ℕ × ℕ => z.2) hr
  unfold typeIIShiftWeight
  change (typeIIRecoveredE (typeIIShiftMap x)).toNat = x.1.1 at he
  change (typeIIRecoveredN (typeIIShiftMap x)).toNat = x.1.2 at hn
  rw [he, hn]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_off_diagonal_energy_eq_shift_image (E N M H : Finset ℕ)
    (η : ℕ → ℕ → ℝ) (α aH : ℕ → ℂ) :
    typeIIOffDiagonalEnergy E N M H η α aH =
      ∑ y ∈ (typeIIOffDiagonalSupport E N M H).image typeIIShiftMap,
        typeIIShiftWeight η α aH y := by
  rw [sum_image (typeII_shift_map_injective E N M H)]
  rw [typeII_off_diagonal_energy_eq_support]
  apply sum_congr rfl
  intro x hx
  exact (typeII_shift_weight_map hx η α aH).symm
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section
variable {H K S G : Type} {Ps : S → Finset ℕ} {P : G → Type}
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : G → ℕ}
  (shared : K → ∀ g, Finset (Fin (M g))) (B : ℕ) (A : K → Type)
  (Δ D : ∀ k, PhysicalSharedLists Ps J → SharedActiveLabels P (shared k) → A k → G → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def PhysicalSmallBigPathEvent : Option (H ⊕ K) →
    PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) → Type _
  | none, _ => PhysicalPermutations S J ell × FullActiveSlotPermutations M
  | some (.inl _), s => CoupledGhostEvent M B s.2
  | some (.inr k), s => PhysicalMarkLists Ps J ell ×
      FullActiveEdgeEvent n (shared k) B (fun _ => A k)
        (Δ k (physicalSharedPrefix s.1.2)) (D k (physicalSharedPrefix s.1.2)) s.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable abbrev physicalSmallBigPathEventFintype [Fintype S] [Fintype G]
    [∀ g, Fintype (P g)] [∀ g p, NeZero (n g p)] [∀ k, Fintype (A k)]
    (tag : Option (H ⊕ K))
    (s : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)) :
    Fintype (PhysicalSmallBigPathEvent n shared B A Δ D tag s) := by
  cases tag with
  | none => dsimp [PhysicalSmallBigPathEvent]; infer_instance
  | some tag => cases tag <;> dsimp [PhysicalSmallBigPathEvent] <;> infer_instance
variable [Fintype S]
  (kbig : ∀ k, SharedActiveLabels P (shared k) → A k → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSmallBigPathEventTarget (tag : Option (H ⊕ K))
    (s : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)) :
    PhysicalSmallBigPathEvent n shared B A Δ D tag s →
      PhysicalSmallBigState Ps J ell
        (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) :=
  match tag with
  | none => fun e => ((s.1.1, physicalPermuteLabels e.1 s.1.2), fullActivePermutation e.2 s.2)
  | some (.inl _) => fun e => (s.1, coupledGhostJointEventTarget M B s.2 e)
  | some (.inr k) => fun e =>
      ((physicalTranslateResidues s.1.1
          (kbig k (productActiveMemorySplit (shared k) B s.2).1 e.2.1 *
            (physicalSharedProduct (physicalSharedPrefix s.1.2) : ℕ)), e.1),
        fullActiveEdgeEventTarget n (shared k) B (fun _ => A k)
          (Δ k (physicalSharedPrefix s.1.2)) (D k (physicalSharedPrefix s.1.2)) s.2 e.2)
variable [Fintype G]
  (ω : ∀ k, A k → ℝ) (μ : ∀ g, P g → ℝ)
  (qghost : H → ℝ) (ρ : ℝ) (V : G → ℝ) (Vs : S → ℝ) (qsmall : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSmallBigPathEventWeight (tag : Option (H ⊕ K))
    (s : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)) :
    PhysicalSmallBigPathEvent n shared B A Δ D tag s → ℝ :=
  match tag with
  | none => fun e => (Fintype.card (PhysicalPermutations S J ell) : ℝ)⁻¹ *
      fullActivePermutationWeight M e.2
  | some (.inl j) => fun e => coupledGhostJointEventWeight
      (fun g => physicalGhostRetention (n g) (qghost j) ρ)
      (fun g => physicalGhostTermination (n g) (qghost j) ρ)
      (fun g => physicalGhostBirth (n g) (qghost j) ρ (V g))
      (fun g => unrestrictedResidueWeight (μ g)) M B s.2 e
  | some (.inr k) => fun e =>
      (if physicalSharedPrefix s.1.2 = physicalSharedPrefix e.1 then
        physicalCompletionMass Vs (fun _ => (∅ : Finset (Fin J))) ell *
          (physicalResidueVertexWeight s.1.2 (Real.sqrt qsmall) s.1.1 *
            physicalResidueVertexWeight e.1 (Real.sqrt qsmall)
              (physicalTranslateResidues s.1.1
                (kbig k (productActiveMemorySplit (shared k) B s.2).1 e.2.1 *
                  (physicalSharedProduct (physicalSharedPrefix s.1.2) : ℕ))))
       else 0) *
        fullActiveEdgeEventWeight n (shared k) B (fun _ => A k)
          (Δ k (physicalSharedPrefix s.1.2)) (D k (physicalSharedPrefix s.1.2))
          (fun _ a => ω k a) μ ρ V s.2 e.2
end
end Bounty
end
section
open Finset Classical
namespace Bounty
section
variable {S G : Type*} [Fintype S] [Fintype G] [dG : DecidableEq G]
  {Ps : S → Finset ℕ} {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
  {J ell : ℕ} {M : G → ℕ} (shared : ∀ g, Finset (Fin (M g))) (B : ℕ)
  (Δ D : PhysicalSharedLists Ps J → SharedActiveLabels P shared → G → ℤ)
  (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
  (kbig : SharedActiveLabels P shared → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSmallBigEventMemoryReindex
    (s : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B))
    (τ : ∀ g, Equiv.Perm (Fin (s.2 g).2.1.val)) :
    PhysicalSmallBigEvent (PhysicalSmallBigFullEvent n shared B Δ D) s ≃
      PhysicalSmallBigEvent (PhysicalSmallBigFullEvent n shared B Δ D)
        (s.1, productMemoryReindex s.2 τ) :=
  Equiv.prodCongr (Equiv.refl _) (fullEdgeMemoryReindex n shared B (fun _ => Unit)
    (fun c _ => Δ (physicalSharedPrefix s.1.2) c)
    (fun c _ => D (physicalSharedPrefix s.1.2) c) s.2 τ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit dG in
theorem physical_small_big_reindex_weight (Vs : S → ℝ) (q : ℝ)
    (s : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B))
    (τ : ∀ g, Equiv.Perm (Fin (s.2 g).2.1.val))
    (e : PhysicalSmallBigEvent (PhysicalSmallBigFullEvent n shared B Δ D) s) :
    physicalSmallBigPositiveWeight Vs q (PhysicalSmallBigFullEvent n shared B Δ D)
      (physicalSmallBigFullWeight n shared B Δ D μ ρ V)
      (fun x => kbig (productActiveMemorySplit shared B x).1)
      (s.1, productMemoryReindex s.2 τ) (physicalSmallBigEventMemoryReindex n shared B Δ D s τ e) =
    physicalSmallBigPositiveWeight Vs q (PhysicalSmallBigFullEvent n shared B Δ D)
      (physicalSmallBigFullWeight n shared B Δ D μ ρ V)
      (fun x => kbig (productActiveMemorySplit shared B x).1) s e := by
  exact congrArg (fun w : ℝ =>
    if physicalSharedPrefix s.1.2 = physicalSharedPrefix e.1 then
      physicalCompletionMass Vs (fun _ => (∅ : Finset (Fin J))) ell *
        (physicalResidueVertexWeight s.1.2 (Real.sqrt q) s.1.1 *
          physicalResidueVertexWeight e.1 (Real.sqrt q) (physicalTranslateResidues s.1.1
            (kbig (productActiveMemorySplit shared B s.2).1 *
              (physicalSharedProduct (physicalSharedPrefix s.1.2) : ℕ)))) * w else 0)
    (full_edge_reindex_weight n shared B (fun _ => Unit)
      (fun c _ => Δ (physicalSharedPrefix s.1.2) c)
      (fun c _ => D (physicalSharedPrefix s.1.2) c) s.2 τ (fun _ _ => 1) μ ρ V e.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_reindex_test
    (s : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B))
    (τ : ∀ g, Equiv.Perm (Fin (s.2 g).2.1.val))
    (e : PhysicalSmallBigEvent (PhysicalSmallBigFullEvent n shared B Δ D) s)
    (F : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) → ℂ)
    (hF : ∀ z, ProductMemorySymmetric (fun x => F (z,x))) :
    F (physicalSmallBigTarget (PhysicalSmallBigFullEvent n shared B Δ D)
      (physicalSmallBigFullTarget n shared B Δ D)
      (fun x => kbig (productActiveMemorySplit shared B x).1)
      (s.1, productMemoryReindex s.2 τ) (physicalSmallBigEventMemoryReindex n shared B Δ D s τ e)) =
    F (physicalSmallBigTarget (PhysicalSmallBigFullEvent n shared B Δ D)
      (physicalSmallBigFullTarget n shared B Δ D)
      (fun x => kbig (productActiveMemorySplit shared B x).1) s e) := by
  exact full_edge_reindex_test n shared B (fun _ => Unit)
    (fun c _ => Δ (physicalSharedPrefix s.1.2) c)
    (fun c _ => D (physicalSharedPrefix s.1.2) c) s.2 τ e.2
    (fun y => F ((physicalTranslateResidues s.1.1
      (kbig (productActiveMemorySplit shared B s.2).1 *
        (physicalSharedProduct (physicalSharedPrefix s.1.2) : ℕ)), e.1), y)) (hF _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_full_signed_memory_symmetric (Vs : S → ℝ) (q : ℝ)
    (Φ : ∀ s : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B),
      PhysicalSmallBigEvent (PhysicalSmallBigFullEvent n shared B Δ D) s → ℂ)
    (hΦ : ∀ (s : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B))
      (τ : ∀ g, Equiv.Perm (Fin (s.2 g).2.1.val))
      (e : PhysicalSmallBigEvent (PhysicalSmallBigFullEvent n shared B Δ D) s),
      Φ (s.1, productMemoryReindex s.2 τ)
        (physicalSmallBigEventMemoryReindex n shared B Δ D s τ e) = Φ s e)
    (F : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) → ℂ)
    (hF : ∀ z, ProductMemorySymmetric (fun x => F (z,x))) :
    ∀ z, ProductMemorySymmetric (fun x =>
      physicalSmallBigFullPhasedAction n shared B Δ D μ ρ V kbig Vs q Φ F (z,x)) := by
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  intro z x g τ
  dsimp only
  refine (congrArg (fun y => physicalSmallBigFullPhasedAction n shared B Δ D μ ρ V kbig Vs q Φ F (z,y))
    (product_memory_reindex_at x g τ)).symm.trans ?_
  unfold physicalSmallBigFullPhasedAction physicalSmallBigPhasedAction
  rw [← (physicalSmallBigEventMemoryReindex n shared B Δ D (z,x)
    (Function.update (fun h => Equiv.refl (Fin (x h).2.1.val)) g τ)).sum_comp]
  apply sum_congr rfl
  intro e _
  let σ := Function.update (fun h => Equiv.refl (Fin (x h).2.1.val)) g τ
  have hw := physical_small_big_reindex_weight n shared B Δ D μ ρ V kbig Vs q (z,x) σ e
  have hp := hΦ (z,x) σ e
  have ht := physical_small_big_reindex_test n shared B Δ D kbig (z,x) σ e F hF
  exact congrArg₂ (fun a b : ℂ => a * b)
    (congrArg₂ (fun a b : ℂ => a * b) (congrArg Complex.ofReal hw) hp) ht
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSmallBigObservablePhase
    (Φ : PhysicalBareResidueState Ps J ell → PhysicalBareResidueState Ps J ell →
      (∀ g, Fin (M g) → P g) → (∀ g, Fin (M g) → P g) →
      (∀ g, EdgeDrawObservation (P g) (shared g)ᶜ.card) → ℂ)
    (s : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B))
    (e : PhysicalSmallBigEvent (PhysicalSmallBigFullEvent n shared B Δ D) s) : ℂ :=
  Φ s.1 (physicalSmallBigTarget (PhysicalSmallBigFullEvent n shared B Δ D)
    (physicalSmallBigFullTarget n shared B Δ D)
    (fun x => kbig (productActiveMemorySplit shared B x).1) s e).1
    (fun g => (s.2 g).1) (fun g => (physicalSmallBigFullTarget n shared B Δ D
      (physicalSharedPrefix s.1.2) s.2 e.2 g).1)
    (fun g => ⟨(e.2.2 g).1, (e.2.2 g).2.1, (e.2.2 g).2.2.2⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [Fintype G] dG in
theorem physical_small_big_observable_phase_reindex
    (Φ : PhysicalBareResidueState Ps J ell → PhysicalBareResidueState Ps J ell →
      (∀ g, Fin (M g) → P g) → (∀ g, Fin (M g) → P g) →
      (∀ g, EdgeDrawObservation (P g) (shared g)ᶜ.card) → ℂ)
    (s : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B))
    (τ : ∀ g, Equiv.Perm (Fin (s.2 g).2.1.val))
    (e : PhysicalSmallBigEvent (PhysicalSmallBigFullEvent n shared B Δ D) s) :
    physicalSmallBigObservablePhase n shared B Δ D kbig Φ (s.1, productMemoryReindex s.2 τ)
      (physicalSmallBigEventMemoryReindex n shared B Δ D s τ e) =
    physicalSmallBigObservablePhase n shared B Δ D kbig Φ s e := by
  exact congrArg (fun target => Φ s.1
    (physicalSmallBigTarget (PhysicalSmallBigFullEvent n shared B Δ D)
      (physicalSmallBigFullTarget n shared B Δ D)
      (fun x => kbig (productActiveMemorySplit shared B x).1) s e).1
    (fun g => (s.2 g).1) target
    (fun g => ⟨(e.2.2 g).1, (e.2.2 g).2.1, (e.2.2 g).2.2.2⟩))
    (funext (full_edge_reindex_active n shared B (fun _ => Unit)
      (fun c _ => Δ (physicalSharedPrefix s.1.2) c)
      (fun c _ => D (physicalSharedPrefix s.1.2) c) s.2 τ e.2))
end
end Bounty
end
section
open Finset Filter Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateCompactAllocationWeight (c L : ℝ) (r jStar : ℕ)
    (x : ∀ slot, candidateQSlotChoices c L r jStar slot) (R : ℝ)
    (take : Fin ((candidateQIndices c L).card*r) → Bool) : ℝ :=
  compactAllocationWeight (candidateAllocationRadius r) _
    (fun i => log (candidateAllocationValue c L r jStar x i))
    (fun i => c*L/2^(candidateAllocationOrder c L r i).1.val)
    (candidateAllocationActive c L r jStar) R take
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_compact_allocation_bounds (c L : ℝ) (r jStar : ℕ)
    (x : ∀ slot, candidateQSlotChoices c L r jStar slot) (R : ℝ)
    (take : Fin ((candidateQIndices c L).card*r) → Bool) :
    0 ≤ candidateCompactAllocationWeight c L r jStar x R take ∧
      candidateCompactAllocationWeight c L r jStar x R take ≤
        candidateAllocationWeight c L r jStar x R take :=
  compact_allocation_weight_bounds _ _ _ _ _ _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_compact_allocation_total_mass_le_one (c L : ℝ) (r jStar : ℕ)
    (x : ∀ slot, candidateQSlotChoices c L r jStar slot) (R : ℝ) :
    (∑ take, candidateCompactAllocationWeight c L r jStar x R take) ≤ 1 :=
  compact_allocation_total_mass_le_one _ _ _ _ _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_compact_allocation_exact {c : ℝ} (hc : 0 < c)
    {r : ℕ} (hr : 6 ≤ r) :
    ∀ᶠ L : ℝ in atTop, ∀ (jStar : ℕ) (x : ∀ slot, candidateQSlotChoices c L r jStar slot)
      (R : ℝ), 0 ≤ R → R ≤ smoothAllocationInventory _
        (fun i => log (candidateAllocationValue c L r jStar x i))
        (candidateAllocationActive c L r jStar)+88*log L →
      (∀ take, candidateCompactAllocationWeight c L r jStar x R take =
        candidateAllocationWeight c L r jStar x R take) ∧
      (∑ take, candidateCompactAllocationWeight c L r jStar x R take) = 1 := by
  filter_upwards [eventually_candidate_allocation_arguments_bounded hc hr] with L hargs
  intro jStar x R hR hcap
  have heq : ∀ take, candidateCompactAllocationWeight c L r jStar x R take =
      candidateAllocationWeight c L r jStar x R take := by
    intro take
    by_cases hpos : 0 < candidateAllocationWeight c L r jStar x R take
    · apply compact_allocation_eq_of_args
      intro i hi
      exact hargs jStar x R take hR hcap hpos i
    · have hb := candidate_compact_allocation_bounds c L r jStar x R take
      have hn := candidate_allocation_weight_nonneg c L r jStar x R take
      linarith
  refine ⟨heq, ?_⟩
  simp only [heq, candidate_allocation_total_mass]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_good_tuple_compact_allocation {c : ℝ} (hc : 0 < c)
    {r : ℕ} (hr : 6 ≤ r) :
    ∀ᶠ L : ℝ in atTop, ∀ (jStar P : ℕ) (hj : jStar ∈ candidateQIndices c L)
      (x : ∀ slot, candidateQSlotChoices c L r jStar slot) (E b : ℝ),
      0 ≤ b → 1 ≤ E →
      exp L ≤ (P*orderedSlotProduct (candidateQSlotChoices c L r jStar) x : ℕ) →
      (P*(x (candidateRoughSlot c L r jStar (by omega) hj)).val : ℕ) ≤ exp (b/2*L) →
      log E ≤ (1-b)*L →
      (∀ take, candidateCompactAllocationWeight c L r jStar x (log E) take =
        candidateAllocationWeight c L r jStar x (log E) take) ∧
      (∑ take, candidateCompactAllocationWeight c L r jStar x (log E) take) = 1 := by
  filter_upwards [eventually_candidate_compact_allocation_exact hc hr,
    eventually_ge_atTop (1 : ℝ)] with L hL hL1
  intro jStar P hj x E b hb hE1 htotal hretained hE
  apply hL jStar x (log E) (log_nonneg hE1)
  have hi := candidate_allocation_inventory_of_product_bounds c L r jStar P (by omega) hj x
    L (b/2*L) htotal hretained
  have hlog := log_nonneg hL1
  nlinarith [mul_nonneg hb (zero_le_one.trans hL1)]
end Bounty
end
section
open Filter MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIIScaleParameters (L U V E Z : ℝ) (k : ℤ) : Fin 4 → ℝ :=
  ![L ^ 88, U / (2 * (k : ℝ) * E), Z / ((k : ℝ) * U * V), 1 / (U * V)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def typeIIScaleEnvelopeExponent (K₀ Cz : ℝ) : ℝ :=
  max 88 (max K₀ (max Cz 0))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_integer_abs_ge_one {k : ℤ} (hk : k ≠ 0) : 1 ≤ |(k : ℝ)| := by
  have hpos : (0 : ℤ) < |k| := abs_pos.mpr hk
  have h : (1 : ℤ) ≤ |k| := by omega
  exact_mod_cast h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_scale_first_coefficient {L U E K₀ : ℝ} {k : ℤ}
    (hL : 0 < L) (hU : 0 < U) (hk : k ≠ 0) (hE : E = U * L ^ (-K₀)) :
    U / (2 * (k : ℝ) * E) = L ^ K₀ / (2 * (k : ℝ)) := by
  have hkr : (k : ℝ) ≠ 0 := by exact_mod_cast hk
  rw [hE, Real.rpow_neg hL.le]
  have hp : L ^ K₀ ≠ 0 := (Real.rpow_pos_of_pos hL K₀).ne'
  field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_scale_parameter_envelope {L U V E Z K₀ Cz : ℝ} {k : ℤ}
    (hL : 1 ≤ L) (hU : 0 < U) (hV : 0 < V) (hZ : 0 ≤ Z) (hk : k ≠ 0)
    (hE : E = U * L ^ (-K₀)) (hUV : 1 ≤ U * V)
    (hZbound : Z / (U * V) ≤ L ^ Cz) :
    ‖typeIIScaleParameters L U V E Z k‖ ≤ L ^ typeIIScaleEnvelopeExponent K₀ Cz := by
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL
  have hk1 := typeII_integer_abs_ge_one hk
  have hUV0 : 0 < U * V := mul_pos hU hV
  have ha : |U / (2 * (k : ℝ) * E)| ≤ L ^ K₀ := by
    rw [typeII_scale_first_coefficient hL0 hU hk hE, abs_div,
      abs_of_pos (Real.rpow_pos_of_pos hL0 K₀), abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact div_le_self (Real.rpow_nonneg hL0.le _) (by linarith)
  have hb : |Z / ((k : ℝ) * U * V)| ≤ L ^ Cz := by
    rw [abs_div, abs_of_nonneg hZ, abs_mul, abs_mul, abs_of_pos hU, abs_of_pos hV]
    have hd : U * V ≤ |(k : ℝ)| * U * V := by nlinarith
    exact (div_le_div_of_nonneg_left hZ hUV0 hd).trans hZbound
  have hc : |1 / (U * V)| ≤ 1 := by
    rw [abs_of_pos (one_div_pos.mpr hUV0)]
    exact div_le_self (by norm_num) hUV
  have hM0 : 0 ≤ typeIIScaleEnvelopeExponent K₀ Cz := by
    unfold typeIIScaleEnvelopeExponent
    exact (le_max_right Cz 0).trans ((le_max_right K₀ (max Cz 0)).trans (le_max_right 88 _))
  apply (pi_norm_le_iff_of_nonneg (Real.rpow_nonneg hL0.le _)).mpr
  intro i
  fin_cases i
  · change ‖L ^ 88‖ ≤ _
    rw [Real.norm_of_nonneg (pow_nonneg hL0.le _), ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hL (le_max_left _ _)
  · change ‖U / (2 * (k : ℝ) * E)‖ ≤ _
    rw [Real.norm_eq_abs]
    exact ha.trans (Real.rpow_le_rpow_of_exponent_le hL
      ((le_max_left K₀ _).trans (le_max_right 88 _)))
  · change ‖Z / ((k : ℝ) * U * V)‖ ≤ _
    rw [Real.norm_eq_abs]
    exact hb.trans (Real.rpow_le_rpow_of_exponent_le hL
      ((le_max_left Cz 0).trans ((le_max_right K₀ _).trans (le_max_right 88 _))))
  · change ‖1 / (U * V)‖ ≤ _
    rw [Real.norm_eq_abs]
    exact hc.trans (Real.one_le_rpow hL hM0)
end Bounty
end
section
open Finset Filter Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_sharp_smoothing_error_bound {c q : ℝ} {r : ℕ}
    (hc : 0 < c) (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1) (A D : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (jStar : ℕ) (T : Finset ℕ) (ψ : ℕ → ℝ) (F : ℕ → ℕ → ℂ),
      arithmeticProductWindow 1 (exp L) ⊆ T →
      (∀ u ∈ T, 0 ≤ ψ u ∧ ψ u ≤ 1) →
      (∀ u ∈ T, u ∉ typeIIBoundaryWindow (exp L) (L^(-B)) →
        ψ u = if u ∈ arithmeticProductWindow 1 (exp L) then 1 else 0) →
      (∀ u ∈ typeIIBoundaryWindow (exp L) (L^(-B)),
        ∀ m ∈ (2*u+1).divisors, ‖F u m‖ ≤ L^A) →
      ‖(∑ u ∈ arithmeticProductWindow 1 (exp L),
          (candidateCoefficient c L q r jStar u : ℂ) *
            (∑ m ∈ (2*u+1).divisors, F u m)) -
        (∑ u ∈ T, (candidateCoefficient c L q r jStar u : ℂ) * (ψ u : ℂ) *
            (∑ m ∈ (2*u+1).divisors, F u m))‖ ≤ exp L * L^(-D) := by
  obtain ⟨B, hB, hbound⟩ := exists_candidate_boundary_divisor_test_bound hc hr hq0 hq1 A D
  refine ⟨B, hB, ?_⟩
  filter_upwards [hbound] with L hL
  intro jStar T ψ F hT hψ hmatch hF
  have herror := finite_divisor_sharp_smoothed_difference_norm_le T
    (typeIIBoundaryWindow (exp L) (L^(-B))) (arithmeticProductWindow 1 (exp L))
    (candidateCoefficient c L q r jStar) ψ F
    (candidate_coefficient_nonneg c L hq0 r jStar) hψ hmatch
  rw [inter_eq_right.mpr hT] at herror
  exact herror.trans (hL jStar F hF)
end Bounty
end
section
open Finset
namespace Bounty
section Endpoints
variable (Q T : Finset ℕ) (α β γ α' β' γ' : ℕ → ℂ)
  {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
  (hα : ∀ m, ‖α m‖ ≤ A) (hβ : ∀ p, ‖β p‖ ≤ B) (hγ : ∀ r, ‖γ r‖ ≤ C)
  (hα' : ∀ m, ‖α' m‖ ≤ A) (hβ' : ∀ p, ‖β' p‖ ≤ B) (hγ' : ∀ r, ‖γ' r‖ ≤ C)
  (S : Finset ℤ) (δ : ℤ) (N : ℕ)
  (hT : ∀ d ∈ T, d ∈ Nat.factoredNumbers Q) (hδ : ∀ d ∈ T, (d : ℤ) ∣ δ)
  (hS : ∀ n ∈ S, 0 ≤ n ∧ n ≤ (N : ℤ))
  (hS' : ∀ n ∈ S, 0 ≤ n + δ ∧ n + δ ≤ (N : ℤ))
include hA hB hC hα hβ hγ hα' hβ' hγ' hT hδ hS hS'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem invariant_triple_endpoint_excluded_cross_bound :
    (∑ n ∈ S.filter (fun n => ∃ d ∈ T, (d : ℤ) ∣ n),
      ‖invariantTripleEndpoint Q α β γ n.natAbs‖ *
      ‖invariantTripleEndpoint Q α' β' γ' (n + δ).natAbs‖) ≤
      ((A * B * C) ^ 2 * (N : ℝ) * (1 + Real.log N) ^ 15) * ∑ d ∈ T, 1 / (d : ℝ) := by
  classical
  let f := fun n : ℤ => ‖invariantTripleEndpoint Q α β γ n.natAbs‖ *
    ‖invariantTripleEndpoint Q α' β' γ' (n + δ).natAbs‖
  have hpos : ∀ n, 0 ≤ f n := fun n => mul_nonneg (norm_nonneg _) (norm_nonneg _)
  have hpoint (n : ℤ) : (if ∃ d ∈ T, (d : ℤ) ∣ n then f n else 0) ≤
      ∑ d ∈ T, if (d : ℤ) ∣ n then f n else 0 := by
    by_cases hn : ∃ d ∈ T, (d : ℤ) ∣ n
    · obtain ⟨d, hd, hdn⟩ := hn
      rw [if_pos ⟨d, hd, hdn⟩]
      calc
        f n = (if (d : ℤ) ∣ n then f n else 0) := (if_pos hdn).symm
        _ ≤ _ := single_le_sum (s := T) (f := fun (e : ℕ) => if (e : ℤ) ∣ n then f n else 0)
          (a := d) (fun e _ => by split_ifs <;> positivity) hd
    · rw [if_neg hn]
      exact sum_nonneg (fun d _ => by split_ifs <;> positivity)
  change (∑ n ∈ S.filter (fun n => ∃ d ∈ T, (d : ℤ) ∣ n), f n) ≤ _
  rw [sum_filter]
  calc
    _ ≤ ∑ n ∈ S, ∑ d ∈ T, if (d : ℤ) ∣ n then f n else 0 :=
      sum_le_sum (fun n _ => hpoint n)
    _ = ∑ d ∈ T, ∑ n ∈ S.filter (fun n => (d : ℤ) ∣ n), f n := by
      rw [sum_comm]
      simp only [sum_filter]
    _ ≤ ∑ d ∈ T, (A * B * C) ^ 2 * (N : ℝ) * (1 + Real.log N) ^ 15 / d := by
      apply sum_le_sum
      intro d hd
      exact invariant_triple_endpoint_cross_multiples Q α β γ α' β' γ'
        hA hB hC hα hβ hγ hα' hβ' hγ' (S.filter (fun n => (d : ℤ) ∣ n)) δ d N
        (hT d hd) (hδ d hd) (fun n hn => (mem_filter.mp hn).2)
        (fun n hn => hS n (mem_filter.mp hn).1)
        (fun n hn => hS' n (mem_filter.mp hn).1)
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro d _
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem invariant_triple_endpoint_exclusion_error
    {Y K : ℝ} (hY : 0 < Y) (hK : 0 ≤ K) (hYlow : ∀ n ∈ S, Y ≤ (n : ℝ))
    (w : ℤ → ℂ) (hw : ∀ n ∈ S, ‖w n‖ ≤ K) :
    let f := fun n : ℤ => (w n / (n : ℂ)) *
      star (invariantTripleEndpoint Q α β γ n.natAbs) *
      invariantTripleEndpoint Q α' β' γ' (n + δ).natAbs
    ‖(∑ n ∈ S, f n) -
      ∑ n ∈ S.filter (fun n => ¬ ∃ d ∈ T, (d : ℤ) ∣ n), f n‖ ≤
      (K / Y) * ((A * B * C) ^ 2 * (N : ℝ) * (1 + Real.log N) ^ 15) *
        ∑ d ∈ T, 1 / (d : ℝ) := by
  classical
  dsimp only
  let bad := fun n : ℤ => ∃ d ∈ T, (d : ℤ) ∣ n
  let f := fun n : ℤ => (w n / (n : ℂ)) *
    star (invariantTripleEndpoint Q α β γ n.natAbs) *
    invariantTripleEndpoint Q α' β' γ' (n + δ).natAbs
  have heq : (∑ n ∈ S, f n) - ∑ n ∈ S.filter (fun n => ¬ bad n), f n =
      ∑ n ∈ S.filter bad, f n := by
    apply sub_eq_iff_eq_add.mpr
    exact (sum_filter_add_sum_filter_not S bad f).symm
  change ‖(∑ n ∈ S, f n) - ∑ n ∈ S.filter (fun n => ¬ bad n), f n‖ ≤ _
  rw [heq]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ n ∈ S.filter bad, (K / Y) *
        (‖invariantTripleEndpoint Q α β γ n.natAbs‖ *
          ‖invariantTripleEndpoint Q α' β' γ' (n + δ).natAbs‖) := by
      apply sum_le_sum
      intro n hn
      have hnS := (mem_filter.mp hn).1
      have hn0 : (0 : ℝ) < n := hY.trans_le (hYlow n hnS)
      have hnC : ‖(n : ℂ)‖ = (n : ℝ) := by
        rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn0]
      dsimp only [f]
      rw [norm_mul, norm_mul, norm_div, norm_star, hnC, mul_assoc]
      exact mul_le_mul_of_nonneg_right (div_le_div₀ hK (hw n hnS) hY (hYlow n hnS))
        (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    _ = (K / Y) * ∑ n ∈ S.filter bad,
        ‖invariantTripleEndpoint Q α β γ n.natAbs‖ *
          ‖invariantTripleEndpoint Q α' β' γ' (n + δ).natAbs‖ := (mul_sum ..).symm
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (invariant_triple_endpoint_excluded_cross_bound Q T α β γ α' β' γ'
          hA hB hC hα hβ hγ hα' hβ' hγ' S δ N hT hδ hS hS') (div_nonneg hK hY.le)
end Endpoints
end Bounty
end
section
open Finset MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMellinPairing
    {G I : Type*} [Fintype G] [DecidableEq G] {P : G → Finset ℕ} {J ell : ℕ}
    (V : G → ℝ) (patterns : Finset I) (C : I → G → Finset (Fin J))
    (q : ℝ) (ζ : I → ℝ) (k : I → ℤ)
    (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (positions : Finset ℤ) (f g : ℤ → ℂ) (X Z v : ℝ) : ℂ :=
  inner ℂ (physicalEndpointVector P V J ell q positions (physicalMellinSource X Z v f))
    (physicalHilbertOperator V patterns C q (fun i => ζ i - v) k K positions
      (physicalEndpointVector P V J ell q positions g))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mellin_root_eq_integral
    {G I : Type*} [Fintype G] [DecidableEq G] {P : G → Finset ℕ} {J ell : ℕ}
    (hP : ∀ g p, p ∈ P g → 0 < p)
    (V : G → ℝ) (hV : ∀ g, 0 < V g) (patterns : Finset I)
    (C : I → G → Finset (Fin J)) {q : ℝ} (hq : 0 ≤ q)
    (ζ : I → ℝ) (k : I → ℤ)
    (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (positions : Finset ℤ) (f g : ℤ → ℂ)
    (hsource : ∀ n ∈ positions, f n ≠ 0 → 0 < n)
    (X Z : ℝ) (hX : X ≠ 0) (hZ : 0 < Z)
    (ρ : ℝ → ℂ) (ν : ℝ → ℝ) (hρ : Integrable ρ) (hν : Continuous ν)
    (Ψ : ℝ → ℂ)
    (hΨ : ∀ t : ℝ, 0 < t → Ψ t = ∫ v : ℝ, ρ v * physicalMellinPhase (ν v) t) :
    physicalMellinRootCorrelation V patterns C q ζ k K positions f g Ψ Z =
      (X : ℂ)⁻¹ * ∫ v : ℝ, ρ v * physicalMellinPairing V patterns C q ζ k K positions f g X Z (ν v) := by
  classical
  let c := physicalMellinAtomCoefficient V patterns C q ζ k K positions f g
  let t := fun a : PhysicalMellinAtom P J ell patterns C positions => physicalMellinAtomArgument Z a
  have he := finite_mellin_sum_representation univ ρ ν hρ hν c t Ψ (by
    intro a _ ha
    apply hΨ
    have hf : f a.1.val.1 ≠ 0 := by
      intro hf
      exact ha (physical_mellin_atom_coefficient_zero V patterns C q ζ k K positions f g a hf)
    exact physical_mellin_atom_argument_pos hZ hP a
      (hsource _ ((mem_physical_cutoff P J ell positions a.1.val).mp a.1.property) hf))
  have hi : (∫ v : ℝ, ρ v * physicalMellinPairing V patterns C q ζ k K positions f g X Z (ν v)) =
      (X : ℂ) * ((physicalStateMass V J ell : ℂ) *
        ∫ v : ℝ, ρ v * ∑ a, c a * physicalMellinPhase (ν v) (t a)) := by
    calc
      _ = ∫ v : ℝ, (X : ℂ) * ((physicalStateMass V J ell : ℂ) *
          (ρ v * ∑ a, c a * physicalMellinPhase (ν v) (t a))) := by
        apply integral_congr_ae
        exact Filter.Eventually.of_forall (fun v => by
          dsimp only [physicalMellinPairing]
          rw [physical_mellin_pairing_atoms hP V hV patterns C hq ζ k K
            positions f g hsource X Z (ν v) (ne_of_gt hZ)]
          dsimp only [c, t]
          ring)
      _ = _ := by rw [integral_const_mul, integral_const_mul]
  rw [physical_mellin_root_as_atoms]
  change (physicalStateMass V J ell : ℂ) * (∑ a, c a * Ψ (t a)) = _
  rw [he, hi]
  have hXc : (X : ℂ) ≠ 0 := by exact_mod_cast hX
  rw [inv_mul_cancel_left₀ hXc]
end Bounty
end
section
open Filter MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_window_fourier_polynomial_cost {B : ℝ} (hB : 0 ≤ B) :
    ∃ H : ℝ, 0 < H ∧ ∀ᶠ L : ℝ in atTop,
      (∫ ξ : ℝ, ‖typeIIWindowFourier (L ^ B) ξ‖) ≤ L ^ H := by
  obtain ⟨d, C, hC, hb⟩ := typeII_window_fourier_l1_polynomial
  refine ⟨B * d + 1, by positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 (C * 2 ^ d))] with L hL
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hCL : C * 2 ^ d ≤ L := (le_max_right _ _).trans hL
  have hp : ‖L ^ B‖ ≤ L ^ B := by rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hL0 B)]
  have hw : (1 + |L ^ B|) ^ d ≤ 2 ^ d * L ^ (B * d) := by
    simpa only [Real.norm_eq_abs] using parameter_weight_le_power hL1 hB hp d
  calc
    _ ≤ C * (1 + |L ^ B|) ^ d := hb _
    _ ≤ C * (2 ^ d * L ^ (B * d)) := mul_le_mul_of_nonneg_left hw hC
    _ = (C * 2 ^ d) * L ^ (B * d) := by ring
    _ ≤ L * L ^ (B * d) := mul_le_mul_of_nonneg_right hCL (Real.rpow_nonneg hL0.le _)
    _ = L ^ (B * d + 1) := by rw [Real.rpow_add hL0, Real.rpow_one]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_window_smoothing_power_cutoff {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) :
    ∃ F : ℝ, 0 < F ∧ ∀ᶠ L : ℝ in atTop, ∀ s : ℝ,
      ‖(typeIIWindowSmooth (L ^ (-B)) (Real.exp s) : ℂ) -
        ∫ ξ in {ξ : ℝ | ‖ξ‖ ≤ L ^ F}, typeIIWindowFourierIntegrand (L ^ B) s ξ‖ ≤
          L ^ (-D) := by
  obtain ⟨d, C, hC, hb⟩ := typeII_window_fourier_truncation_polynomial 1
  let F : ℝ := B * d + D + 1
  refine ⟨F, by dsimp [F]; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (max 1 (C * 2 ^ d))] with L hL
  have hL1 : 1 ≤ L := (le_max_left _ _).trans hL
  have hL0 : 0 < L := lt_of_lt_of_le zero_lt_one hL1
  have hCL : C * 2 ^ d ≤ L := (le_max_right _ _).trans hL
  have hp : ‖L ^ B‖ ≤ L ^ B := by rw [Real.norm_eq_abs, abs_of_pos (Real.rpow_pos_of_pos hL0 B)]
  have hw : (1 + |L ^ B|) ^ d ≤ 2 ^ d * L ^ (B * d) := by
    simpa only [Real.norm_eq_abs] using parameter_weight_le_power hL1 hB hp d
  have hid : (L ^ (-B))⁻¹ = L ^ B := by rw [Real.rpow_neg hL0.le, inv_inv]
  have hδ : 0 < L ^ (-B) := Real.rpow_pos_of_pos hL0 _
  intro s
  have heq := typeII_window_log_cutoff_eq_smooth hδ s
  rw [hid] at heq
  rw [← heq]
  have hpower : 0 ≤ (L ^ F) ^ (-(1 : ℝ)) := Real.rpow_nonneg (Real.rpow_nonneg hL0.le _) _
  calc
    _ ≤ C * (1 + |L ^ B|) ^ d * (L ^ F) ^ (-(1 : ℝ)) := by
      simpa only [Nat.cast_one] using hb (L ^ B) (L ^ F) (Real.rpow_pos_of_pos hL0 F) s
    _ ≤ C * (2 ^ d * L ^ (B * d)) * (L ^ F) ^ (-(1 : ℝ)) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hw hC.le) hpower
    _ = (C * 2 ^ d) * (L ^ (B * d) * (L ^ F) ^ (-(1 : ℝ))) := by ring
    _ ≤ L * (L ^ (B * d) * (L ^ F) ^ (-(1 : ℝ))) :=
      mul_le_mul_of_nonneg_right hCL (mul_nonneg (Real.rpow_nonneg hL0.le _) hpower)
    _ = L ^ (-D) := by
      rw [← Real.rpow_mul hL0.le, mul_neg_one, ← Real.rpow_add hL0]
      conv_lhs => lhs; rw [← Real.rpow_one L]
      rw [← Real.rpow_add hL0]
      congr 1
      dsimp [F]
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_window_mellin_power_cutoff {B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D) :
    ∃ F : ℝ, 0 < F ∧ ∀ᶠ L : ℝ in atTop, ∀ e h x : ℝ, 0 < e → 0 < h → 0 < x →
      ‖(typeIIWindowSmooth (L ^ (-B)) (e * h / x) : ℂ) -
        ∫ ξ in {ξ : ℝ | ‖ξ‖ ≤ L ^ F},
          ((x : ℂ) ^ (-((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) *
            (e : ℂ) ^ (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I) *
            (h : ℂ) ^ (((2 * Real.pi * ξ : ℝ) : ℂ) * Complex.I)) *
              typeIIWindowFourier (L ^ B) ξ‖ ≤ L ^ (-D) := by
  obtain ⟨F, hF, hf⟩ := typeII_window_smoothing_power_cutoff hB hD
  refine ⟨F, hF, ?_⟩
  filter_upwards [hf] with L hL
  intro e h x he hh hx
  have harg : 0 < e * h / x := div_pos (mul_pos he hh) hx
  have ht := hL (Real.log (e * h / x))
  rw [Real.exp_log harg] at ht
  convert ht using 2
  congr 1
  apply integral_congr_ae
  filter_upwards [] with ξ
  unfold typeIIWindowFourierIntegrand
  rw [typeII_window_mellin_phase he hh hx ξ]
end Bounty
end
section
open Finset MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateWindowMellinKernel (L : ℝ) (u : ℕ) (ξ : ℝ) : ℂ :=
  (Real.exp L : ℂ) ^ (-((2*Real.pi*ξ : ℝ) : ℂ)*Complex.I) *
    (u : ℂ) ^ (((2*Real.pi*ξ : ℝ) : ℂ)*Complex.I)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_window_mellin_kernel_eq_exp (L : ℝ) {u : ℕ} (hu : 0 < u) (ξ : ℝ) :
    candidateWindowMellinKernel L u ξ =
      Complex.exp (((2*Real.pi*ξ*Real.log ((u:ℝ)/Real.exp L) : ℝ) : ℂ)*Complex.I) := by
  have h := typeII_window_mellin_phase (e := (u:ℝ)) (h := 1) (x := Real.exp L)
    (by exact_mod_cast hu) (by norm_num) (Real.exp_pos L) ξ
  simpa only [mul_one, Complex.ofReal_natCast, Complex.ofReal_one, Complex.one_cpow,
    candidateWindowMellinKernel] using h.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_window_mellin_kernel_integrable (L B : ℝ) {u : ℕ} (hu : 0 < u) :
    Integrable (fun ξ : ℝ => candidateWindowMellinKernel L u ξ * typeIIWindowFourier (L^B) ξ) := by
  apply (typeII_window_fourier_integrand_integrable (L^B)
    (Real.log ((u:ℝ)/Real.exp L))).congr
  apply Filter.Eventually.of_forall
  intro ξ
  dsimp only
  rw [candidate_window_mellin_kernel_eq_exp L hu]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteWindowMellinIntegrand (L B : ℝ) (S : Finset ℕ)
    (a G : ℕ → ℂ) (ξ : ℝ) : ℂ :=
  ∑ u ∈ S, a u * (candidateWindowMellinKernel L u ξ * typeIIWindowFourier (L^B) ξ) * G u
section
variable
  (L B : ℝ)
  (S : Finset ℕ)
  (a G : ℕ → ℂ)
include L B S a G
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_window_mellin_integrand_separated  (ξ : ℝ) :
    finiteWindowMellinIntegrand L B S a G ξ =
      (Real.exp L : ℂ)^(-((2*Real.pi*ξ : ℝ):ℂ)*Complex.I) * typeIIWindowFourier (L^B) ξ *
        ∑ u ∈ S, a u * (u:ℂ)^(((2*Real.pi*ξ : ℝ):ℂ)*Complex.I) * G u := by
  simp only [finiteWindowMellinIntegrand, candidateWindowMellinKernel, mul_sum]
  apply sum_congr rfl
  intro u hu
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_window_mellin_integrable  (hS : ∀ u ∈ S, 0 < u) :
    Integrable (finiteWindowMellinIntegrand L B S a G) := by
  apply integrable_finsetSum
  intro u hu
  exact ((candidate_window_mellin_kernel_integrable L B (hS u hu)).const_mul (a u)).mul_const (G u)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_window_mellin_setIntegral  (hS : ∀ u ∈ S, 0 < u) (E : Set ℝ) :
    (∫ ξ in E, finiteWindowMellinIntegrand L B S a G ξ) =
      ∑ u ∈ S, a u * (∫ ξ in E,
        candidateWindowMellinKernel L u ξ * typeIIWindowFourier (L^B) ξ) * G u := by
  unfold finiteWindowMellinIntegrand
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro u hu
    rw [integral_mul_const, integral_const_mul]
  · intro u hu
    exact (((candidate_window_mellin_kernel_integrable L B (hS u hu)).const_mul (a u)).mul_const
      (G u)).integrableOn
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_window_mellin_error_le (L B : ℝ) (S : Finset ℕ)
    (a G ψ : ℕ → ℂ) (hS : ∀ u ∈ S, 0 < u) (E : Set ℝ) (ε : ℝ)
    (hε : ∀ u ∈ S, ‖ψ u - (∫ ξ in E,
      candidateWindowMellinKernel L u ξ * typeIIWindowFourier (L^B) ξ)‖ ≤ ε) :
    ‖(∑ u ∈ S, a u * ψ u * G u) -
      (∫ ξ in E, finiteWindowMellinIntegrand L B S a G ξ)‖ ≤
        ε * ∑ u ∈ S, ‖a u‖ * ‖G u‖ := by
  rw [finite_window_mellin_setIntegral L B S a G hS E, ← sum_sub_distrib]
  calc
    _ ≤ ∑ u ∈ S, ‖a u * ψ u * G u - a u *
        (∫ ξ in E, candidateWindowMellinKernel L u ξ * typeIIWindowFourier (L^B) ξ) * G u‖ :=
      norm_sum_le _ _
    _ ≤ ∑ u ∈ S, ε * (‖a u‖ * ‖G u‖) := by
      apply sum_le_sum
      intro u hu
      rw [show a u * ψ u * G u - a u *
          (∫ ξ in E, candidateWindowMellinKernel L u ξ * typeIIWindowFourier (L^B) ξ) * G u =
          a u * (ψ u - (∫ ξ in E,
            candidateWindowMellinKernel L u ξ * typeIIWindowFourier (L^B) ξ)) * G u by ring,
        norm_mul, norm_mul]
      have hh := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hε u hu) (norm_nonneg (a u))) (norm_nonneg (G u))
      nlinarith only [hh]
    _ = _ := (mul_sum ..).symm
end Bounty
end
section
open Classical
namespace Bounty
section Full
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*}
  (n : (g : Fin N) → P g → ℕ) {M : Fin N → ℕ}
  (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*)
  (Δ D : ∀ k c, A k c → Fin N → ℤ)
  (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
end Full
end Bounty
end
section
open Finset
namespace Bounty
end Bounty
end
section
open Finset MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_additive_convolution_dyadic_support (S : Finset ℕ) (a : ℕ → ℂ)
    {Y H v : ℝ} (_hY : 0 < Y) (hH : 0 < H) (hsmall : H ≤ Y/8)
    (hS : ∀ n ∈ S, Y ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2*Y)
    (hv : v ∉ Set.Icc (Y/2) (3*Y)) : localAdditiveConvolution S a H v = 0 := by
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_log_convolution_continuousOn (S : Finset ℕ) (a : ℕ → ℂ)
    (hS : ∀ n ∈ S, 0 < n) {Y : ℝ} (hY : 0 < Y) (H : ℝ) :
    ContinuousOn (localLogConvolution S a H) (Set.Icc (Y/2) (3*Y)) := by
  have hv : ∀ v ∈ Set.Icc (Y/2) (3*Y), v ≠ 0 := by
    intro v hv
    have : 0 < v := by linarith [hv.1]
    exact this.ne'
  apply continuousOn_finsetSum
  intro n hn
  apply continuousOn_const.mul
  apply localMellinKernelSchwartz.continuous.comp_continuousOn
  apply ContinuousOn.div_const
  apply continuousOn_id.mul
  apply ContinuousOn.log
  · exact continuousOn_const.div continuousOn_id hv
  · intro v hv'
    exact div_ne_zero (by exact_mod_cast (hS n hn).ne') (hv v hv')
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_convolution_difference (S : Finset ℕ) (a : ℕ → ℂ) (H v : ℝ) :
    localAdditiveConvolution S a H v - localLogConvolution S a H v =
      ∑ n ∈ S, a n * (localMellinKernelSchwartz (((n:ℝ)-v)/H) -
        localMellinKernelSchwartz (v*Real.log ((n:ℝ)/v)/H)) := by
  simp only [localAdditiveConvolution, localLogConvolution, mul_sub, sum_sub_distrib]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_local_fourier_log_energy_constant :
    ∃ C : ℝ, 0 < C ∧ ∀ (S : Finset ℕ) (a : ℕ → ℂ) (Y H : ℝ),
      0 < Y → 1 ≤ H → H ≤ Y/8 →
      (∀ n ∈ S, Y ≤ (n:ℝ) ∧ (n:ℝ) ≤ 2*Y) →
      (∫ β in {β : ℝ | |β| ≤ 1/H}, ‖localAdditivePolynomial S a β‖^2) ≤
        (8/H^2) * (∫ v in Set.Icc (Y/2) (3*Y), ‖localLogConvolution S a H v‖^2) +
          C * (H/Y)^2 * (∑ n ∈ S, ‖a n‖^2) := by
  obtain ⟨C, hC, herr⟩ := exists_actual_local_kernel_error_constant
  refine ⟨8*C, by positivity, ?_⟩
  intro S a Y H hY hH hsmall hS
  have hHp : 0 < H := lt_of_lt_of_le zero_lt_one hH
  have hSpos : ∀ n ∈ S, 0 < n := by
    intro n hn
    exact_mod_cast hY.trans_le (hS n hn).1
  have hla := local_additive_convolution_contDiff S a H
  have hll := local_log_convolution_continuousOn S a hSpos hY H
  have hlaInt : IntegrableOn (fun v => ‖localAdditiveConvolution S a H v‖^2) (Set.Icc (Y/2) (3*Y)) :=
    (hla.continuous.norm.pow 2).integrableOn_Icc
  have hllInt : IntegrableOn (fun v => ‖localLogConvolution S a H v‖^2) (Set.Icc (Y/2) (3*Y)) :=
    (hll.norm.pow 2).integrableOn_Icc
  have hdInt : IntegrableOn (fun v => ‖localAdditiveConvolution S a H v-localLogConvolution S a H v‖^2) (Set.Icc (Y/2) (3*Y)) :=
    ((hla.continuous.continuousOn.sub hll).norm.pow 2).integrableOn_Icc
  have htri (v : ℝ) : ‖localAdditiveConvolution S a H v‖^2 ≤
      2*‖localLogConvolution S a H v‖^2 +
        2*‖localAdditiveConvolution S a H v-localLogConvolution S a H v‖^2 := by
    have hn := norm_add_le (localLogConvolution S a H v)
      (localAdditiveConvolution S a H v-localLogConvolution S a H v)
    have he : localLogConvolution S a H v + (localAdditiveConvolution S a H v-localLogConvolution S a H v) = localAdditiveConvolution S a H v := by abel
    rw [he] at hn
    have hs := pow_le_pow_left₀ (norm_nonneg _) hn 2
    nlinarith [sq_nonneg (‖localLogConvolution S a H v‖-
      ‖localAdditiveConvolution S a H v-localLogConvolution S a H v‖)]
  have hti := integral_mono hlaInt ((hllInt.const_mul 2).add (hdInt.const_mul 2)) htri
  simp only [Pi.add_apply] at hti
  rw [integral_add (hllInt.const_mul 2) (hdInt.const_mul 2), integral_const_mul,
    integral_const_mul] at hti
  have he := herr S a hSpos Y H hY hH hsmall
  simp_rw [← local_convolution_difference S a H] at he
  have heq : (∫ v : ℝ, ‖localAdditiveConvolution S a H v‖^2) =
      ∫ v in Set.Icc (Y/2) (3*Y), ‖localAdditiveConvolution S a H v‖^2 := by
    symm
    apply setIntegral_eq_integral_of_forall_compl_eq_zero
    intro v hv
    rw [local_additive_convolution_dyadic_support S a hY hHp hsmall hS hv, norm_zero, zero_pow (by decide)]
  apply (local_fourier_energy_le_convolution S a hHp).trans
  rw [heq]
  calc
    _ ≤ (4/H^2) * (2*(∫ v in Set.Icc (Y/2) (3*Y), ‖localLogConvolution S a H v‖^2) +
        2*(∫ v in Set.Icc (Y/2) (3*Y), ‖localAdditiveConvolution S a H v-localLogConvolution S a H v‖^2)) :=
      mul_le_mul_of_nonneg_left hti (by positivity)
    _ = (8/H^2)*(∫ v in Set.Icc (Y/2) (3*Y), ‖localLogConvolution S a H v‖^2) +
        8*((∫ v in Set.Icc (Y/2) (3*Y), ‖localAdditiveConvolution S a H v-localLogConvolution S a H v‖^2)/H^2) := by ring
    _ ≤ (8/H^2)*(∫ v in Set.Icc (Y/2) (3*Y), ‖localLogConvolution S a H v‖^2) +
        8*(C*(H/Y)^2*(∑ n ∈ S, ‖a n‖^2)) := by linarith
    _ = _ := by ring
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weighted_small_mark_extraction_error_energy
    {G : Type*} [Fintype G]
    (P : G → Finset ℕ) {q v : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hv : 0 < v)
    (V : G → ℝ) (t : G → ℕ) (T : ℕ)
    (hV : ∀ g, v ≤ V g) (ht : ∀ g, t g ≤ T)
    (hprime : ∀ g, ∀ p ∈ P g, p.Prime)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (g : G) (k : ℕ) (htg : t g = k + 1) (big : Finset G) (hsmall : g ∉ big)
    (b : GroupMarkedLists (fun h : big => P h.val) (fun h : big => t h.val) → ℂ)
    {H : ℝ} (hH : 0 ≤ H) (hb : ∀ L, ‖b L‖ ≤ H)
    (Q : Finset ℕ) (hQ : P g ⊆ Q) (α β γ : ℕ → ℂ)
    {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hα : ∀ m, ‖α m‖ ≤ A) (hβ : ∀ p, ‖β p‖ ≤ B) (hγ : ∀ r, ‖γ r‖ ≤ C)
    (positions : Finset ℕ) (N : ℕ) (hpos : ∀ n ∈ positions, 0 < n ∧ n ≤ N) :
    let c := fun n : ℕ => groupMarkedAverage
      (fun h : big => P h.val) (fun h : big => t h.val) (n : ℤ) b
    (∑ n ∈ positions,
      ‖weightedGroupMarkedSum P q V t (n : ℤ) (fun L => b (fun h : big => L h.val)) *
          invariantTripleEndpoint Q α β γ n -
        markedPrimePeel univ P q V t g k (fun m => c m * invariantTripleEndpoint Q α β γ m) n‖ ^ 2) ≤
      H ^ 2 * (((markedDivisorBound q v T) ^ Fintype.card G * (1 + 2 * Real.log N / v)) ^ 2 *
        (((A * B * C) ^ 2 * (N : ℝ) * (1 + Real.log N) ^ 15) *
          ∑ p ∈ P g, 1 / (p : ℝ) ^ 2)) := by
  classical
  dsimp only
  have hc (n : ℕ) :
      ‖groupMarkedAverage (fun h : big => P h.val) (fun h : big => t h.val) (n : ℤ) b‖ ≤ H :=
    group_marked_average_norm_le _ _ _ b hH (fun L => hb L.val)
  have hinv (n p : ℕ) (hp : p ∈ P g) (hpn : p ∣ n) :=
    group_marked_selected_average_div_prime P t big (fun h _ => hprime h)
      hdis g hsmall hp (hprime g p hp) hpn b
  have h := invariant_marked_coefficient_peel_error_energy univ P hq0 hq1 hv V t T
    (fun h _ => hV h) (fun h _ => ht h) (fun h _ => hprime h) hdis
    g (mem_univ g) k htg Q hQ α β γ hA hB hC hα hβ hγ positions N hpos
    (fun n => groupMarkedAverage (fun h : big => P h.val) (fun h : big => t h.val) (n : ℤ) b)
    (fun n _ => hc n) (fun n _ p hp hpn => hinv n p hp hpn)
  simpa only [weighted_group_marked_sum_selected_average, mul_assoc, card_univ] using h
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_big_projected_pairing
    {S G : Type*} [Fintype S] [DecidableEq S] [Fintype G] [DecidableEq G]
    {Ps : S → Finset ℕ} [∀ p : PhysicalPrime Ps, NeZero p.2.val]
    {P Z : G → Type*} [∀ g, Fintype (P g)] [∀ g, Fintype (Z g)]
    {J ell : ℕ} {M : G → ℕ} {B : ℕ}
    (Vs : S → ℝ) (q : ℝ) (μ : ∀ g, P g → ℝ) (ν : ∀ g, Z g → ℝ)
    (sourceGate targetGate : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P Z M B) → ℂ)
    (hsg : ∀ s (τ : FullActiveSlotPermutations M),
      sourceGate (s.1, fullActivePermutation τ s.2) = sourceGate s)
    (htg : ∀ s (τ : FullActiveSlotPermutations M),
      targetGate (s.1, fullActivePermutation τ s.2) = targetGate s)
    (T : (PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P Z M B) → ℂ) →
      PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P Z M B) → ℂ)
    (A : PhysicalSharedLists Ps J →
      (ProductBoundedOrderedState P Z M B → PhysicalResidues Ps → ℂ) →
      ProductBoundedOrderedState P Z M B → PhysicalResidues Ps → ℂ)
    (hpair : ∀ u f : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P Z M B) → ℂ,
      (∑ s, (physicalSmallBigMeasure Vs (productMemoryWeight μ ν) s : ℂ) *
        (starRingEnd ℂ) (u s) * T f s) =
      ∑ d, ∑ r, ∑ x, (productMemoryWeight μ ν x : ℂ) *
        (starRingEnd ℂ) (physicalSmallBigCondition Vs q (fun s => sourceGate s * u s) d x r) *
        A d (physicalSmallBigCondition Vs q (fun s => targetGate s * f s) d) x r)
    (u f : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P Z M B) → ℂ) :
    (∑ s, (physicalSmallBigMeasure Vs (productMemoryWeight μ ν) s : ℂ) *
      (starRingEnd ℂ) (u s) *
        physicalSmallBigBigAverage (T (physicalSmallBigBigAverage f)) s) =
    ∑ d, ∑ r, ∑ x, (productMemoryWeight μ ν x : ℂ) *
      (starRingEnd ℂ) (physicalSmallBigCondition Vs q (fun s => sourceGate s * u s) d x r) *
      fullActiveAverage (fun y => A d
        (fun z rs => fullActiveAverage
          (fun w => physicalSmallBigCondition Vs q (fun s => targetGate s * f s) d w rs) z)
        y r) x := by
  rw [physical_small_big_big_average_self_adjoint, hpair]
  have hs : (fun s => sourceGate s * physicalSmallBigBigAverage u s) =
      physicalSmallBigBigAverage (fun s => sourceGate s * u s) := by
    funext s
    exact physical_small_big_gate_big_average sourceGate u hsg s
  have ht : (fun s => targetGate s * physicalSmallBigBigAverage f s) =
      physicalSmallBigBigAverage (fun s => targetGate s * f s) := by
    funext s
    exact physical_small_big_gate_big_average targetGate f htg s
  rw [hs, ht]
  have htc : physicalSmallBigCondition Vs q
      (physicalSmallBigBigAverage (fun s => targetGate s * f s)) =
      fun d x r => fullActiveAverage
        (fun y => physicalSmallBigCondition Vs q (fun s => targetGate s * f s) d y r) x := by
    funext d x r
    exact physical_small_big_condition_big_average Vs q _ d x r
  rw [htc]
  simp_rw [physical_small_big_condition_big_average]
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro r _
  exact (fullActiveAverage_self_adjoint μ ν
    (fun x => physicalSmallBigCondition Vs q (fun s => sourceGate s * u s) d x r)
    (fun y => A d
      (fun z rs => fullActiveAverage
        (fun w => physicalSmallBigCondition Vs q (fun s => targetGate s * f s) d w rs) z) y r)).symm
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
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
  (f : PhysicalSmallBigState Ps J ell (ProductBoundedOrderedState P Z M B) → ℂ)
include S G sharedInstance1 sharedInstance2 sharedInstance3 sharedInstance4 Ps P Z J ell M B f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_averages_commute
     :
    physicalSmallBigAverage (physicalSmallBigBigAverage f) =
      physicalSmallBigBigAverage (physicalSmallBigAverage f) := by
  funext s
  simp only [physicalSmallBigAverage, physicalSmallBigBigAverage, fullActiveAverage, mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro τ _
  apply sum_congr rfl
  intro σ _
  change _ * (_ * f ((s.1.1, physicalPermuteLabels σ s.1.2), fullActivePermutation τ s.2)) =
    _ * (_ * f ((s.1.1, physicalPermuteLabels σ s.1.2), fullActivePermutation τ s.2))
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_joint_average_eq_big_small
     :
    physicalSmallBigJointAverage f = physicalSmallBigBigAverage (physicalSmallBigAverage f) :=
  physical_small_big_averages_commute f
end
end Bounty
end
section
open Finset Classical
namespace Bounty
section Energy
variable {S G : Type*} [Fintype S] [Fintype G] [dG : DecidableEq G]
  {Ps : S → Finset ℕ} [∀ p : PhysicalPrime Ps, NeZero p.2.val]
  {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)] {J ell : ℕ}
  (Vs : S → ℝ) (hVs : ∀ s, 0 < Vs s) (μ : ∀ g, P g → ℝ)
  (q ρ : ℝ) (V : G → ℝ) (v vmax : ℝ) (M : G → ℕ) (B : ℕ)
  (hμ : ∀ g p, 0 < μ g p) (hmass : ∀ g, ∑ p, μ g p ≤ 2)
  (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hρ : 0 < ρ)
  (hV : ∀ g, 0 ≤ V g) (hVmax : ∀ g, V g ≤ vmax) (hv : 0 < v)
  (hD : q / ρ ^ 2 + ((1 - q) / ρ) / v ≤ 1)
  (hC : ∀ g, q / ρ ^ 2 + ((1 - q) * V g / ρ) / v ≤ 1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hVs hμ hmass hq0 hq1 hρ hV hVmax hv hD hC in
theorem physical_small_big_ghost_phase_energy_le_uniform
    (phase : ∀ s : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B),
      CoupledGhostEvent M B s.2 → ℂ)
    (hphase : ∀ s e, ‖phase s e‖ ≤ 1)
    (F : PhysicalSmallBigState Ps J ell
      (ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) → ℂ)
    (hF : ∀ s, ProductMemorySymmetric (fun x => F (s, x))) :
    physicalSmallBigEnergy Vs (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
      (physicalSmallBigGhostAction (fun g => physicalGhostRetention (n g) q ρ)
        (fun g => physicalGhostTermination (n g) q ρ)
        (fun g => physicalGhostBirth (n g) q ρ (V g))
        (fun g => unrestrictedResidueWeight (μ g)) M B phase F) ≤
      physicalGhostUniformEnergyBound ρ vmax v ^ Fintype.card G *
        physicalSmallBigEnergy Vs (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g))) F := by
  cases Subsingleton.elim dG (Classical.typeDecidableEq G)
  apply physical_small_big_fiber_energy_le Vs hVs _ F _ _
  intro s
  apply finiteWeightedEnergy_le_of_envelope_domination
    (productMemoryWeight μ (fun g => unrestrictedResidueWeight (n := n g) (μ g)))
    (productMemoryWeight_nonneg μ (fun g => unrestrictedResidueWeight (n := n g) (μ g))
      (fun g p => (hμ g p).le) (fun g z => (hμ g z.1).le))
    (fun x => F (s,x)) _
    (coupledGhostCutoffOperator (fun g => physicalGhostRetention (n g) q ρ)
      (fun g z => |physicalGhostTermination (n g) q ρ z|)
      (fun g z => |physicalGhostBirth (n g) q ρ (V g) z|)
      (fun g => unrestrictedResidueWeight (μ g)) M B (fun _ _ => 1))
  · intro x
    exact (coupled_ghost_cutoff_norm_le_positive_re
      (fun g => physicalGhostRetention (n g) q ρ)
      (fun g => physicalGhostTermination (n g) q ρ)
      (fun g => physicalGhostBirth (n g) q ρ (V g))
      (fun g => unrestrictedResidueWeight (μ g))
      (by intro g z; unfold physicalGhostRetention; split_ifs
          · exact div_nonneg hq0 (sq_nonneg ρ)
          · exact zero_le_one)
      (fun g z => (hμ g z.1).le) M B (fun x e => phase (s,x) e)
      (fun x e => hphase (s,x) e) (fun x => F (s,x)) x).trans (Complex.re_le_norm _)
  · rw [coupled_ghost_cutoff_one_eq_coordinate_action]
    have h := physical_ghost_absolute_cutoff_product_energy_le n μ q ρ V v vmax M B
        hμ hmass hq0 hq1 hρ hV hVmax hv hD hC univ (complexNormEnvelope (fun x => F (s,x)))
        (complexNormEnvelope_memory_symmetric _ (hF s))
    simp only [physicalAbsoluteGhostCutoffProductOperator, physicalAbsoluteGhostProductOperator,
      physicalAbsoluteBoundedGhostOperator, card_univ] at h
    convert h using 1
variable [dS : DecidableEq S]
end Energy
end Bounty
end
section
open MeasureTheory
open scoped FourierTransform
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def centeredLocalMellinPolynomial
    (S : Finset ℕ) (a : ℕ → ℂ) (Y t : ℝ) : ℂ :=
  Complex.exp (((-t*Real.log Y:ℝ):ℂ)*Complex.I) * localMellinPolynomial S a t
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem centered_local_mellin_polynomial_continuous
    (S : Finset ℕ) (a : ℕ → ℂ) (Y : ℝ) :
    Continuous (centeredLocalMellinPolynomial S a Y) := by
  have hp := local_mellin_polynomial_continuous S a
  unfold centeredLocalMellinPolynomial
  fun_prop
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem centered_local_mellin_polynomial_norm
    (S : Finset ℕ) (a : ℕ → ℂ) (Y t : ℝ) :
    ‖centeredLocalMellinPolynomial S a Y t‖ = ‖localMellinPolynomial S a t‖ := by
  unfold centeredLocalMellinPolynomial
  rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_log_convolution_mellin_coordinates
    (S : Finset ℕ) (a : ℕ → ℂ) (hS : ∀ n ∈ S, 0 < n)
    {h Y : ℝ} (hh : 0 < h) (hY : 0 < Y) (u : ℝ) :
    localLogConvolution S a (h*Y) (Y*Real.exp u) =
      ((h/(2*Real.pi):ℝ):ℂ) *
        localMellinTransform h (centeredLocalMellinPolynomial S a Y) u := by
  have hv : 0 < Y*Real.exp u := mul_pos hY (Real.exp_pos u)
  rw [local_mellin_representation S a hS hv (mul_pos hh hY)]
  have hc : h*Y/(2*Real.pi*(Y*Real.exp u)) = (h/(2*Real.pi))*Real.exp (-u) := by
    rw [Real.exp_neg]
    field_simp
  rw [hc]
  unfold localMellinTransform
  rw [Complex.ofReal_mul, mul_assoc]
  apply congrArg (fun z : ℂ => ((h/(2*Real.pi) : ℝ) : ℂ) * z)
  apply congrArg (fun z : ℂ => (Real.exp (-u) : ℂ) * z)
  apply integral_congr_ae
  filter_upwards [] with t
  have hfreq : (h/(2*Real.pi)*Real.exp (-u))*t = Real.exp (-u)*(h*t)/(2*Real.pi) := by ring
  rw [hfreq, Real.log_mul hY.ne' (Real.exp_ne_zero u), Real.log_exp]
  unfold centeredLocalMellinPolynomial
  have hexp : Complex.exp (((-t*(Real.log Y+u):ℝ):ℂ)*Complex.I) =
      Complex.exp (((-t*u:ℝ):ℂ)*Complex.I) *
        Complex.exp (((-t*Real.log Y:ℝ):ℂ)*Complex.I) := by
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  rw [hexp]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem scaled_exponential_log_dyad_image {Y : ℝ} (hY : 0 < Y) :
    (fun u : ℝ => Y*Real.exp u) '' Set.Icc (Real.log (1/2:ℝ)) (Real.log 3) =
      Set.Icc (Y/2) (3*Y) := by
  have hc : Continuous (fun u : ℝ => Y*Real.exp u) := by fun_prop
  have hm : StrictMono (fun u : ℝ => Y*Real.exp u) :=
    fun a b hab => mul_lt_mul_of_pos_left (Real.exp_strictMono hab) hY
  rw [hc.image_Icc_of_strictMono hm, Real.exp_log (by norm_num : (0:ℝ)<1/2),
    Real.exp_log (by norm_num : (0:ℝ)<3)]
  congr 1 <;> ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem logarithmic_dyad_integral_substitution {Y : ℝ} (hY : 0 < Y) (F : ℝ → ℝ) :
    (∫ v in Set.Icc (Y/2) (3*Y), F v) =
      ∫ u in Set.Icc (Real.log (1/2:ℝ)) (Real.log 3), Y*Real.exp u * F (Y*Real.exp u) := by
  rw [← scaled_exponential_log_dyad_image hY]
  have hi : Set.InjOn (fun u : ℝ => Y*Real.exp u)
      (Set.Icc (Real.log (1/2:ℝ)) (Real.log 3)) := by
    intro a ha b hb hab
    apply Real.exp_injective
    exact (mul_left_cancel₀ hY.ne') hab
  rw [integral_image_eq_integral_abs_deriv_smul measurableSet_Icc
    (fun u hu => ((Real.hasDerivAt_exp u).const_mul Y).hasDerivWithinAt) hi]
  apply integral_congr_ae
  filter_upwards [] with u
  rw [abs_of_pos (mul_pos hY (Real.exp_pos u)), smul_eq_mul]
end Bounty
end
section
open MeasureTheory
open scoped ComplexConjugate
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_local_mellin_transform_energy_constant {j : ℕ} (hj : 2 ≤ j) :
    ∃ C : ℝ, 0 < C ∧ ∀ h : ℝ, 0 < h → ∀ g : ℝ → ℂ, Continuous g →
      (∃ M : ℝ, ∀ t, ‖g t‖ ≤ M) →
      Integrable (fun u : ℝ => ‖(typeIISmoothRho 2 u : ℂ) * localMellinTransform h g u‖^2) ∧
      (∫ u in Set.Icc (Real.log (1/2:ℝ)) (Real.log 3), ‖localMellinTransform h g u‖^2) ≤
        C * ∫ t : ℝ, (1+|h*t|)^(-(j:ℝ)) * ‖g t‖^2 := by
  obtain ⟨M₀, M₁, M₂, hM₀, hM₁, hM₂, hderiv⟩ :=
    local_mellin_amplitude_uniform_derivatives (4*j)
  obtain ⟨C₀, hC₀, hCi, hFourier⟩ := local_mellin_amplitude_product_fourier_bound (4*j)
  have hCbase : 0 ≤ C₀*(2*Real.pi^2)*(2:ℝ)^j := by positivity
  refine ⟨C₀*(2*Real.pi^2)*(2:ℝ)^j+1, by linarith, ?_⟩
  intro h hh g hg hgBound
  obtain ⟨M, hgM⟩ := hgBound
  let f : ℝ → ℂ := fun t => (mellinDecayWeight j h t : ℂ) * g t
  have hfc : Continuous f :=
    (Complex.continuous_ofReal.comp (mellin_decay_weight_continuous j h)).mul hg
  have hfi : Integrable f := mellin_weighted_bounded_integrable hj hh hg hgM
  have hf2 : Integrable (fun t => ‖f t‖^2) :=
    mellin_weighted_bounded_square_integrable hj hh hg hgM
  have hab (v u : ℝ) : ‖localMellinAmplitude (4*j) v u‖ ≤ M₀ := (hderiv v u).1
  have hsupp := local_mellin_amplitude_zero (4*j)
  have hloc := oscillatory_schur_energy_integrable
    (local_mellin_amplitude_joint_continuous (4*j)) hM₀ hab hsupp hfc hfi h
  have hbound := oscillatory_schur_energy_bound
    (local_mellin_amplitude_joint_continuous (4*j)) hM₀ hab hsupp hC₀ hFourier hfc hfi hf2 h
  have heq (u : ℝ) : (∫ t : ℝ, Complex.exp (((-t*u:ℝ):ℂ)*Complex.I) *
      localMellinAmplitude (4*j) (h*t) u * f t) =
      (typeIISmoothRho 2 u : ℂ) * localMellinTransform h g u :=
    (local_mellin_transform_weighted_representation j h g u).symm
  simp_rw [heq] at hloc hbound
  refine ⟨hloc, ?_⟩
  have hsame : (∫ u in Set.Icc (Real.log (1/2:ℝ)) (Real.log 3), ‖localMellinTransform h g u‖^2) =
      ∫ u in Set.Icc (Real.log (1/2:ℝ)) (Real.log 3),
        ‖(typeIISmoothRho 2 u : ℂ) * localMellinTransform h g u‖^2 := by
    apply setIntegral_congr_fun measurableSet_Icc
    intro u hu
    dsimp only
    rw [local_mellin_rho_one_on_log_dyad hu, Complex.ofReal_one, one_mul]
  rw [hsame]
  calc
    _ ≤ ∫ u : ℝ, ‖(typeIISmoothRho 2 u : ℂ) * localMellinTransform h g u‖^2 :=
      setIntegral_le_integral hloc (Filter.Eventually.of_forall (fun u => sq_nonneg _))
    _ ≤ C₀*(2*Real.pi^2) * ∫ t : ℝ, ‖f t‖^2 := hbound
    _ ≤ C₀*(2*Real.pi^2) * ((2:ℝ)^j *
        ∫ t : ℝ, (1+|h*t|)^(-(j:ℝ))*‖g t‖^2) :=
      mul_le_mul_of_nonneg_left (mellin_weighted_square_energy_bound hj hh hg hgM) (by positivity)
    _ ≤ _ := by
      have hE : 0 ≤ ∫ t : ℝ, (1+|h*t|)^(-(j:ℝ))*‖g t‖^2 :=
        integral_nonneg (fun t => by positivity)
      nlinarith
end Bounty
end
section
open Finset Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeII_finite_smooth_divisor_sum_restrict {L B : ℝ} (hL : 0 < L)
    (S : Finset ℕ) (hS : arithmeticProductWindow 1 (exp L) ⊆ S)
    (a : ℕ → ℂ) (F : ℕ → ℕ → ℂ) :
    (∑ u ∈ S, a u * (typeIIWindowSmooth (L^(-B)) ((u : ℝ)/exp L) : ℂ) *
        ∑ m ∈ (2*u+1).divisors, F u m) =
      ∑ u ∈ arithmeticProductWindow 1 (exp L),
        a u * ∑ m ∈ (2*u+1).divisors,
          (typeIIWindowSmooth (L^(-B)) ((u : ℝ)/exp L) : ℂ) * F u m := by
  rw [typeII_smooth_sum_restrict (exp_pos L) (rpow_pos_of_pos hL _) S hS]
  simp only [← mul_sum, mul_assoc]
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem logarithmic_first_derivative_signed (a b : ℤ) (V t : ℝ)
    (ha : 0 < (a : ℝ)) (haV : (a : ℝ) ≤ V) (hbV : (b : ℝ)+1 ≤ V)
    (ht : t ≠ 0) (htmax : |t| ≤ Real.pi*(a : ℝ)) :
    ‖∑ n ∈ Icc a b, Complex.exp ((t*Real.log (n : ℝ) : ℝ)*Complex.I)‖ ≤
      4*Real.pi*V/|t| := by
  by_cases htp : 0 < t
  · rw [abs_of_pos htp] at htmax ⊢
    exact logarithmic_first_derivative_positive a b V t ha haV hbV htp htmax
  · have htn : t < 0 := lt_of_le_of_ne (le_of_not_gt htp) ht
    have hpos := logarithmic_first_derivative_positive a b V (-t) ha haV hbV
      (by linarith) (by rwa [abs_of_neg htn] at htmax)
    rw [abs_of_neg htn]
    have he := norm_sum_exp_phase_neg (Icc a b) (fun n => t*Real.log (n : ℝ))
    simp only [← neg_mul] at he
    rw [he] at hpos
    exact hpos
end Bounty
end
section
open Filter
open scoped Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_prime_exceptional_intervals_subpower {a beta c A d ε : ℝ}
    (ha : 0 < a) (ha1 : a ≤ 1) (hbeta : beta < 1) (hc : 0 ≤ c) (hA : 0 ≤ A)
    (hd : 0 < d) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (s : Finset ℕ), (∀ p ∈ s, Nat.Prime p) →
      ∀ (coeff : s → ℂ) (Y P R : ℝ),
      1 ≤ Y → d * L ≤ Real.log Y → Real.log Y ≤ c * L →
      Real.exp (L ^ a) / 2 ≤ P → P ≤ Real.exp (L ^ beta) →
      0 ≤ R → R ≤ Y →
      (∀ p ∈ s, P ≤ (p : ℝ) ∧ (p : ℝ) ≤ 2 * P) →
      (∀ p : s, ‖coeff p‖ ≤ 1) →
      ((primeExceptionalIntervals s coeff (L ^ (-A)) R).card : ℝ) ≤ Y ^ ε := by
  filter_upwards [eventually_prime_moment_exp_le_rpow ha hbeta
      (zero_le_one.trans (prime_moment_actual_exponent_one_le hc hA)) hd hε,
    eventually_ge_atTop (Real.exp 1)] with L hsub hL
  intro s hs coeff Y P R hY hloglo hloghi hPlo hPhi hR hRY hband hcoeff
  exact (prime_exceptional_intervals_subexponential_bound s hs coeff ha.le ha1 hc hA
    hL hY hloghi hPlo hPhi hR hRY hband hcoeff).trans
      (hsub Y (zero_lt_one.trans_le hY) hloglo)
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_reciprocal_polynomial_div (s : Finset ℕ) (coeff : s → ℂ)
    (B t : ℝ) :
    primeReciprocalPolynomial s (fun p => coeff p / (B : ℂ)) t =
      primeReciprocalPolynomial s coeff t / (B : ℂ) := by
  unfold primeReciprocalPolynomial
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro p _
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_normalized_coefficient_norm_le_one (s : Finset ℕ) (coeff : s → ℂ)
    {B : ℝ} (hB : 0 < B) (hcoeff : ∀ p : s, ‖coeff p‖ ≤ B) (p : s) :
    ‖coeff p / (B : ℂ)‖ ≤ 1 := by
  rw [norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hB]
  exact (div_le_one hB).mpr (hcoeff p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_bounded_coefficient_threshold {B L : ℝ} (A : ℝ)
    (hB : 0 < B) (hBL : B ≤ L) :
    L ^ (-(A + 1)) ≤ L ^ (-A) / B := by
  have hL : 0 < L := hB.trans_le hBL
  rw [show -(A + 1) = -A - 1 by ring, Real.rpow_sub hL, Real.rpow_one]
  exact div_le_div_of_nonneg_left (Real.rpow_nonneg hL.le _) hB hBL
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_exceptional_intervals_normalize_subset (s : Finset ℕ)
    (coeff : s → ℂ) {B L : ℝ} (A R : ℝ) (hB : 0 < B) (hBL : B ≤ L) :
    primeExceptionalIntervals s coeff (L ^ (-A)) R ⊆
      primeExceptionalIntervals s (fun p => coeff p / (B : ℂ))
        (L ^ (-(A + 1))) R := by
  intro i hi
  obtain ⟨t, ht, hR, hlarge⟩ := (mem_primeExceptionalIntervals s coeff _ R i).mp hi
  apply (mem_primeExceptionalIntervals s (fun p => coeff p / (B : ℂ)) _ R i).mpr
  refine ⟨t, ht, hR, ?_⟩
  rw [prime_reciprocal_polynomial_div, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hB]
  exact (prime_bounded_coefficient_threshold A hB hBL).trans_lt
    ((div_lt_div_iff_of_pos_right hB).mpr hlarge)
end Bounty
end
section
open Finset
namespace Bounty
section
variable
  (hs : List ℝ)
  (q a u lo hi : ℝ)
  (l r : ℤ)
  (hq : 0 < q)
  (hu : u ≠ 0)
  (hlr : l ≤ r)
  (hhs : ∀ h ∈ hs, 0 < h)
  (hlo : 0 < lo)
  (hlohi : lo ≤ hi)
  (hbox : ∀ x ∈ Set.Icc (l:ℝ) ((r:ℝ)+1),
      lo ≤ x+a/q ∧ x+a/q+hs.sum ≤ hi)
include hs q a u lo hi l r hq hu hlr hhs hlo hlohi hbox
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integer_mixed_logarithmic_sum_bound
     :
    let d := hs.length+2
    let lam := hs.prod * |u| * ((hs.length+1).factorial:ℝ) / hi^d
    let A := (hi/lo)^d
    ‖∑ n ∈ Icc l r, realUnitPhase
      (mixedForwardDifference hs (fun y => u * Real.log (q*y+a)) (n:ℝ))‖ ≤
      6*(A*((r:ℝ)-l+1)*Real.sqrt lam+2/Real.sqrt lam) := by
  dsimp only
  let lam := hs.prod * |u| * ((hs.length+1).factorial:ℝ) / hi^(hs.length+2)
  let A := (hi/lo)^(hs.length+2)
  have hhi : 0 < hi := lt_of_lt_of_le hlo hlohi
  have hprod : 0 < hs.prod := List.prod_pos hhs
  have hlam : 0 < lam := by dsimp only [lam]; positivity
  have hA : 1 ≤ A := by
    apply one_le_pow₀
    exact (le_div_iff₀ hlo).mpr (by simpa using hlohi)
  have hhs0 : ∀ h ∈ hs, 0 ≤ h := fun h hh => (hhs h hh).le
  have hcurv : hs.prod * |u| * ((1+hs.length).factorial:ℝ) /
        lo^(1+hs.length+1) = A*lam := by
    have hd : 1+hs.length+1 = hs.length+2 := by omega
    have hf : 1+hs.length = hs.length+1 := by omega
    rw [hd, hf]
    dsimp only [A, lam]
    rw [div_pow]
    field_simp
  have hcurvlow : hs.prod * |u| * ((1+hs.length).factorial:ℝ) /
        hi^(1+hs.length+1) = lam := by
    have hd : 1+hs.length+1 = hs.length+2 := by omega
    rw [hd, Nat.add_comm 1 hs.length]
  have hf : ∀ x ∈ Set.Icc (l:ℝ) ((r:ℝ)+1),
      HasDerivAt (mixedForwardDifference hs (fun y => u*Real.log (q*y+a)))
        (mixedForwardDifference hs (logarithmicDerivativeChain u (a/q) 1) x) x := by
    intro x hx
    exact (mixed_affine_logarithmic_phase_derivatives hs q a u x hq hhs0
      (lt_of_lt_of_le hlo (hbox x hx).1)).1
  have hf' : ∀ x ∈ Set.Icc (l:ℝ) ((r:ℝ)+1),
      HasDerivAt (mixedForwardDifference hs (logarithmicDerivativeChain u (a/q) 1))
        (mixedForwardDifference hs (logarithmicDerivativeChain u (a/q) 2) x) x := by
    intro x hx
    exact (mixed_affine_logarithmic_phase_derivatives hs q a u x hq hhs0
      (lt_of_lt_of_le hlo (hbox x hx).1)).2
  rcases le_total 0 (u*(-1:ℝ)^(1+hs.length)) with hp | hn
  · apply integer_second_derivative_sum_bound hlr hlam hA hf hf'
    intro x hx
    have hb := mixed_logarithmic_difference_positive_bounds_on_box hs u (a/q) 1 x lo hi
      hhs0 hlo (hbox x hx).1 (hbox x hx).2 hp
    rwa [hcurv, hcurvlow] at hb
  · apply integer_second_derivative_sum_bound_negative hlr hlam hA hf hf'
    intro x hx
    have hb := mixed_logarithmic_difference_negative_bounds_on_box hs u (a/q) 1 x lo hi
      hhs0 hlo (hbox x hx).1 (hbox x hx).2 hn
    rw [hcurv, hcurvlow] at hb
    simpa only [neg_mul] using hb
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integer_mixed_logarithmic_exp_sum_bound
     :
    let d := hs.length+2
    let lam := hs.prod * |u/(2*Real.pi)| * ((hs.length+1).factorial:ℝ) / hi^d
    let A := (hi/lo)^d
    ‖∑ n ∈ Icc l r, Complex.exp
      ((mixedForwardDifference hs (fun y => u * Real.log (q*y+a)) (n:ℝ) : ℂ)*Complex.I)‖ ≤
      6*(A*((r:ℝ)-l+1)*Real.sqrt lam+2/Real.sqrt lam) := by
  have hne : u/(2*Real.pi) ≠ 0 := div_ne_zero hu (by positivity)
  have hb := integer_mixed_logarithmic_sum_bound hs q a (u/(2*Real.pi)) lo hi l r
    hq hne hlr hhs hlo hlohi hbox
  have hf : (fun y => u/(2*Real.pi)*Real.log (q*y+a)) =
      (fun y => (u*Real.log (q*y+a))/(2*Real.pi)) := by funext y; ring
  rw [hf] at hb
  simpa only [real_unit_phase_mixed_div_two_pi] using hb
end
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_unshared_tagged_mem {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (C : G → Finset (Fin J))
    (L : PhysicalMarkLists P J ell) (p : PhysicalPrime P) :
    p ∈ physicalMarkedPrimes L \ physicalSharedPrimes C L ↔
      p.2 ∈ univ.image (physicalGroupUnsharedEmbedding C L p.1) := by
  rw [mem_sdiff, mem_physical_marked_primes, physical_group_unshared_embedding_mem]
  simp only [mem_physical_shared_primes, mem_physical_group_shared_primes]
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem selected_marked_prime_peel_four_convolution
    {G : Type*} [Fintype G] [DecidableEq G]
    (P : G → Finset ℕ) (Q : Finset ℕ) (q : ℝ) (V : G → ℝ)
    (t u : G → ℕ) (g : G) (k : ℕ) (big : Finset G)
    (b : GroupMarkedLists (fun g : big => P g.val) (fun g : big => u g.val) → ℂ)
    (α β γ : ℕ → ℂ) (hP : ∀ g, ∀ p ∈ P g, p.Prime) (hPQ : ∀ g, P g ⊆ Q)
    (hα : ∀ d, ¬ Disjoint d.primeFactors Q → α d = 0)
    (hβ : ∀ d, ¬ Disjoint d.primeFactors Q → β d = 0)
    {n : ℕ} (hn : n ≠ 0) :
    markedPrimePeel univ P q V t g k
      (fun m => groupMarkedAverage (fun g : big => P g.val) (fun g : big => u g.val)
        (m : ℤ) b * invariantTripleEndpoint Q α β γ m) n =
      endpointFourConvolution (fun p => if p ∈ P g then 1 / (V g : ℂ) else 0) α β
        (fun r => selectedMarkedWeight P Q q V (Function.update t g k) u big b (fun _ => 1) r *
          γ (primePoolFreePart Q r)) n := by
  have h := prime_peel_weighted_triple_convolution (P g) Q (fun _ => 1 / (V g : ℂ))
    (selectedMarkedWeight P Q q V (Function.update t g k) u big b (fun _ => 1)) α β γ
    (selected_marked_weight_mul_free P Q q V (Function.update t g k) u big b
      (fun _ => 1) hP hPQ) hα hβ hn
  simpa only [markedPrimePeel, selectedMarkedWeight, one_mul, mul_sum, mul_ite,
    mul_zero, mul_assoc] using h
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_four_convolution_reciprocal_power_energy {c E : ℝ} (hc : 0 ≤ c) :
    ∀ᶠ L : ℝ in atTop, ∀ (δ α β γ : ℕ → ℂ) (D A B C U : ℝ),
      0 ≤ D → 0 ≤ A → 0 ≤ B → 0 ≤ C → 1 ≤ U → Real.log U ≤ c * L →
      D * A * B * C ≤ L ^ E →
      (∀ n, ‖δ n‖ ≤ D) → (∀ n, ‖α n‖ ≤ A) →
      (∀ n, ‖β n‖ ≤ B) → (∀ n, ‖γ n‖ ≤ C) →
      ∀ S : Finset ℕ, (∀ n ∈ S, U ≤ (n : ℝ) ∧ (n : ℝ) ≤ 2 * U) →
      (∑ n ∈ S, ‖endpointFourConvolution δ α β γ n / (n : ℂ)‖ ^ 2) ≤
        L ^ (2 * E + 16) / U := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (3 * (1 + Real.log 3 + c) ^ (15 : ℕ))] with L hL hlarge
  intro δ α β γ D A B C U hD hA hB hC hU hlog hprod hδ hα hβ hγ S hband
  have hU0 : 0 < U := zero_lt_one.trans_le hU
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hS : ∀ n ∈ S, 0 < n ∧ n ≤ ⌈2 * U⌉₊ := by
    intro n hn
    constructor
    · exact_mod_cast hU0.trans_le (hband n hn).1
    · exact_mod_cast (hband n hn).2.trans (Nat.le_ceil (2 * U))
  have hraw := endpoint_four_convolution_reciprocal_energy δ α β γ
    hD hA hB hC hU0 hδ hα hβ hγ S ⌈2 * U⌉₊ hS (fun n hn => (hband n hn).1)
  have hN : (⌈2 * U⌉₊ : ℝ) ≤ 3 * U := by
    have hh := Nat.ceil_lt_add_one (by linarith : 0 ≤ 2 * U)
    linarith
  have hlog0 : 0 ≤ 1 + Real.log ⌈2 * U⌉₊ := by
    linarith [Real.log_natCast_nonneg ⌈2 * U⌉₊]
  have hprod0 : 0 ≤ D * A * B * C := by positivity
  have hsq : (D * A * B * C) ^ (2 : ℕ) ≤ (L ^ E) ^ (2 : ℕ) :=
    pow_le_pow_left₀ hprod0 hprod 2
  have hbudget := four_convolution_log_budget hc hL hlarge hU hlog
  calc
    _ ≤ (D * A * B * C) ^ (2 : ℕ) *
        ((⌈2 * U⌉₊ : ℝ) * (1 + Real.log ⌈2 * U⌉₊) ^ (15 : ℕ)) / U ^ (2 : ℕ) := hraw
    _ ≤ (L ^ E) ^ (2 : ℕ) * (3 * U * (1 + Real.log ⌈2 * U⌉₊) ^ (15 : ℕ)) /
        U ^ (2 : ℕ) := by gcongr
    _ = (L ^ E) ^ (2 : ℕ) * (3 * (1 + Real.log ⌈2 * U⌉₊) ^ (15 : ℕ)) / U := by
      field_simp
    _ ≤ (L ^ E) ^ (2 : ℕ) * L ^ (16 : ℕ) / U := by gcongr
    _ = L ^ (2 * E + 16) / U := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hL0.le,
        ← Real.rpow_natCast, ← Real.rpow_add hL0]
      congr 2
      norm_num
      ring
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem four_dyadic_factor_product_bounds {UD UA UB UC : ℝ} {d a b c : ℕ}
    (hUD : 0 < UD) (hUA : 0 < UA) (hUB : 0 < UB) (hUC : 0 < UC)
    (hd : UD ≤ (d : ℝ) ∧ (d : ℝ) ≤ 2*UD) (ha : UA ≤ (a : ℝ) ∧ (a : ℝ) ≤ 2*UA)
    (hb : UB ≤ (b : ℝ) ∧ (b : ℝ) ≤ 2*UB) (hc : UC ≤ (c : ℝ) ∧ (c : ℝ) ≤ 2*UC) :
    UD*UA*UB*UC ≤ (d*a*b*c : ℕ) ∧ (d*a*b*c : ℕ) ≤ 16*(UD*UA*UB*UC) := by
  rcases hd with ⟨hdlo,hdhi⟩
  rcases ha with ⟨halo,hahi⟩
  rcases hb with ⟨hblo,hbhi⟩
  rcases hc with ⟨hclo,hchi⟩
  push_cast
  constructor
  · gcongr
  · calc
      _ ≤ (2*UD)*(2*UA)*(2*UB)*(2*UC) := by gcongr
      _ = _ := by ring
end Bounty
end
section
open Finset Classical
namespace Bounty
section Common
variable {J K Z : Type*} {N : ℕ} (M : Fin N → ℕ) (B : ℕ)
  (steps : List (Option (J ⊕ K)))
end Common
section Actual
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*}
  (n : (g : Fin N) → P g → ℕ) {M : Fin N → ℕ}
  (S : K → (g : Fin N) → Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*)
  (Δ D : ∀ k c, A k c → Fin N → ℤ) (steps : List (Option (J ⊕ K)))
  (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
  (θ : (Fin (Fintype.card (FullMixedCommonBirthAddress M B steps)) ×
    Fin (Fintype.card (FullMixedCommonBirthAddress M B steps))) → ℝ)
  (encode : ((g : Fin N) × P g) → ℤ)
  (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
  (p : FullPermutationMixedPath n S B A Δ D steps x)
end Actual
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem selected_marked_weight_norm_le_rpow {G : Type*} [Fintype G]
    (P : G → Finset ℕ) (Q : Finset ℕ) {q v L K B : ℝ}
    (hq0 : 0 ≤ q) (hq1 : q < 1) (hv : 0 < v) (hL : 0 < L)
    (V : G → ℝ) (t u : G → ℕ) (T : ℕ) (big : Finset G)
    (hV : ∀ g, v ≤ V g) (ht : ∀ g, t g ≤ T)
    (hcard : (Fintype.card G : ℝ) ≤ K*Real.log L)
    (b : GroupMarkedLists (fun g : big => P g.val) (fun g : big => u g.val) → ℂ)
    (hb : ∀ l, ‖b l‖ ≤ L^B) (κ : ℕ → ℂ) (hκ : ∀ d, ‖κ d‖ ≤ 1) (n : ℕ) :
    ‖selectedMarkedWeight P Q q V t u big b κ n‖ ≤
      L^(K*Real.log (markedDivisorBound q v T)+B) := by
  have hw := marked_divisor_weight_le_rpow univ P hq0 hq1 hv hL V t T
    (fun g _ => hV g) (fun g _ => ht g) (by simpa only [card_univ] using hcard) (n : ℤ)
  have hw0 := marked_divisor_weight_nonneg univ P hq0 V t
    (fun g _ => hv.le.trans (hV g)) (n : ℤ)
  have hb' := group_marked_average_norm_le (fun g : big => P g.val)
    (fun g : big => u g.val) (n : ℤ) b (Real.rpow_nonneg hL.le B) (fun l => hb l.val)
  rw [selectedMarkedWeight,norm_mul,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg hw0]
  calc
    _ ≤ (1*L^(K*Real.log (markedDivisorBound q v T)))*L^B :=
      mul_le_mul (mul_le_mul (hκ _) hw hw0 (by norm_num)) hb'
        (norm_nonneg _) (by positivity)
    _ = _ := by rw [one_mul,← Real.rpow_add hL]
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sigma_subtype_base_val_ext {A B : Type*} {R : A → B → Prop}
    (x y : Σ a, {b // R a b}) (hbase : x.1 = y.1) (hval : x.2.val = y.2.val) : x = y := by
  rcases x with ⟨a, ⟨u, hu⟩⟩
  rcases y with ⟨b, ⟨v, hv⟩⟩
  dsimp only at hbase hval
  subst b
  subst v
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalCutListSigmaEquiv {G : Type*} (P : G → Finset ℕ) {J : ℕ}
    (C : G → Finset (Fin J)) (ell : ℕ) :
    PhysicalMarkLists P J ell ≃ Σ s : PhysicalCutSharedEmbedding P C, PhysicalCutCompletion P C ell s where
  toFun L := ⟨physicalCutShared C L, physicalCutCompletionOfList C L⟩
  invFun d := physicalCutGlue C d.1 d.2
  left_inv L := physical_cut_glue_of_list C L
  right_inv d := by
    rcases d with ⟨s, ⟨u, hu⟩⟩
    apply sigma_subtype_base_val_ext
    · exact physical_cut_glue_shared C s ⟨u, hu⟩
    · change (fun g => (physicalCutListEquiv P C ell (physicalCutGlue C s ⟨u, hu⟩) g).val.2) = u
      rw [physical_cut_glue_split]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def sigmaSameBasePairEquiv {A : Type*} {B : A → Type*} :
    {x : (Σ a, B a) × (Σ a, B a) // x.1.1 = x.2.1} ≃ Σ a, B a × B a where
  toFun x := by
    rcases x with ⟨⟨⟨a, u⟩, ⟨b, v⟩⟩, h⟩
    dsimp only at h
    subst b
    exact ⟨a, u, v⟩
  invFun x := ⟨(⟨x.1, x.2.1⟩, ⟨x.1, x.2.2⟩), rfl⟩
  left_inv x := by
    rcases x with ⟨⟨⟨a, u⟩, ⟨b, v⟩⟩, h⟩
    dsimp only at h
    subst b
    rfl
  right_inv x := by
    rcases x with ⟨a, u, v⟩
    rfl
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_bad_vertex_coefficient_norm_le {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Finset ℕ} {J ell : ℕ} (C : G → Finset (Fin J))
    (L R : PhysicalMarkLists P J ell) (hshared : physicalSharedCompatible C L R)
    (hprime : ∀ g p, p ∈ P g → p.Prime)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    {q : ℝ} (hq0 : 0 < q) (hq1 : q ≤ 1) (w z : ℤ)
    (bad : Prop) [Decidable bad] (K : ℂ) {H : ℝ} (hK : ‖K‖ ≤ H) :
    ‖if bad then
        ((physicalVertexWeight L q ((physicalSharedFactor C L : ℤ) * w) *
          physicalVertexWeight R q ((physicalSharedFactor C L : ℤ) * z) : ℝ) : ℂ) * K
      else 0‖ ≤
      (physicalUnsharedVertex C L q w * physicalUnsharedVertex C R q z) *
        (H / q ^ (2 * ∑ g : G, (J - (C g).card))) * (if bad then 1 else 0) := by
  have hn (T : PhysicalMarkLists P J ell) (n : ℤ) : 0 ≤ physicalVertexWeight T q n := by
    unfold physicalVertexWeight
    split_ifs
    · exact prod_nonneg (fun g _ => pow_nonneg hq0.le _)
    · exact le_rfl
  have hp := mul_nonneg (hn L ((physicalSharedFactor C L : ℤ) * w))
    (hn R ((physicalSharedFactor C L : ℤ) * z))
  have ho := physical_shared_vertex_pair_overlap_bound C L R hshared hprime hdis hq0 hq1 w z
  by_cases hb : bad
  · rw [if_pos hb, if_pos hb, mul_one, norm_mul, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg hp]
    calc
      _ ≤ ((physicalUnsharedVertex C L q w * physicalUnsharedVertex C R q z) /
          q ^ (2 * ∑ g : G, (J - (C g).card))) * H :=
        mul_le_mul ho hK (norm_nonneg K) (hp.trans ho)
      _ = _ := by ring
  · simp only [if_neg hb, norm_zero, mul_zero, le_refl]
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem invariant_harmonic_pair_error (Q : Finset ℕ) (α β γ α' β' γ' : ℕ → ℂ)
    {A B C : ℝ} (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (hα : ∀ m, ‖α m‖ ≤ A) (hβ : ∀ p, ‖β p‖ ≤ B) (hγ : ∀ r, ‖γ r‖ ≤ C)
    (hα' : ∀ m, ‖α' m‖ ≤ A) (hβ' : ∀ p, ‖β' p‖ ≤ B) (hγ' : ∀ r, ‖γ' r‖ ≤ C)
    (S : Finset ℤ) (δ : ℤ) (N : ℕ)
    (hS : ∀ n ∈ S, 0 ≤ n ∧ n ≤ (N : ℤ))
    (hS' : ∀ n ∈ S, 0 ≤ n + δ ∧ n + δ ≤ (N : ℤ))
    {Y K M0 M1 ε : ℝ} (hY : 0 < Y) (hK : 0 ≤ K) (hM0 : 0 ≤ M0)
    (hM1 : 0 ≤ M1) (hε : 0 ≤ ε) (hYlow : ∀ n ∈ S, Y ≤ (n : ℝ))
    (θ e : ℤ → ℂ) (W0 W1 : ℤ → ℝ)
    (hθ : ∀ n ∈ S, ‖θ n‖ ≤ K)
    (hW0 : ∀ n ∈ S, 0 ≤ W0 n ∧ W0 n ≤ M0)
    (hW1 : ∀ n ∈ S, 0 ≤ W1 n ∧ W1 n ≤ M1)
    (he : ∀ n ∈ S, ‖e n‖ ≤ W0 n * W1 n * ε) :
    ‖∑ n ∈ S, (θ n / (n : ℂ)) *
      star (invariantTripleEndpoint Q α β γ n.natAbs) *
      invariantTripleEndpoint Q α' β' γ' (n+δ).natAbs * e n‖ ≤
      (K * M0 * M1 * ε / Y) * ((A*B*C)^2 * (N : ℝ) * (1+Real.log N)^15) := by
  have hweight : ∀ n ∈ S, ‖θ n * e n‖ ≤ K * M0 * M1 * ε := by
    intro n hn
    rw [norm_mul]
    have he' : ‖e n‖ ≤ M0 * M1 * ε := (he n hn).trans
      (mul_le_mul_of_nonneg_right
        (mul_le_mul (hW0 n hn).2 (hW1 n hn).2 (hW1 n hn).1 hM0) hε)
    calc
      _ ≤ K * (M0 * M1 * ε) := mul_le_mul (hθ n hn) he' (norm_nonneg _) hK
      _ = _ := by ring
  have hb := invariant_triple_endpoint_harmonic_multiples Q α β γ α' β' γ'
    hA hB hC hα hβ hγ hα' hβ' hγ' S δ 1 N
    (Nat.mem_factoredNumbers_of_primeFactors_subset (by norm_num) (by simp))
    (by simp) (by simp) hS hS' hY (by positivity) hYlow
    (fun n => θ n * e n) hweight
  simp only [Nat.cast_one, div_one] at hb
  convert hb using 1
  apply congrArg (fun z : ℂ => ‖z‖)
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
noncomputable def physicalFixedRootCorrelation
    {G : Type*} [Fintype G] [DecidableEq G] {P : G → Finset ℕ} {J ell : ℕ}
    (V : G → ℝ) (C : G → Finset (Fin J)) (q ζ : ℝ) (k : ℤ)
    (K : PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P C → ℂ)
    (aux : PhysicalAuxLabels P C) (positions : Finset ℤ)
    (f g : ℤ → ℂ) (Ψ : ℝ → ℂ) (Z : ℝ) : ℂ :=
  (physicalStateMass V J ell : ℂ) *
    ∑ x ∈ physicalCutoff P J ell positions, ∑ y ∈ physicalCutoff P J ell positions,
      if y.1 = x.1 + k * (physicalD C x.2.val aux : ℕ) then
        Ψ ((x.1 : ℝ) / (Z * physicalD C x.2.val aux)) * (x.1 : ℂ)⁻¹ *
        (starRingEnd ℂ) (f x.1) * physicalBarePatternScalar V C ζ K aux x.2.val y.2.val *
        g y.1 * ((physicalVertexWeight x.2.val q x.1 * physicalVertexWeight y.2.val q y.1 : ℝ) : ℂ)
      else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootPositionTerm
    {G : Type*} [Fintype G] {P : G → Finset ℕ} {J ell : ℕ}
    (V : G → ℝ) (C : G → Finset (Fin J)) (q ζ : ℝ) (k : ℤ)
    (K : PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P C → ℂ)
    (aux : PhysicalAuxLabels P C) (f g : ℤ → ℂ) (Ψ : ℝ → ℂ) (Z : ℝ)
    (L R : PhysicalMarkLists P J ell) (n : ℤ) : ℂ :=
  let t := n + k * (physicalD C L aux : ℕ)
  Ψ ((n : ℝ) / (Z * physicalD C L aux)) * (n : ℂ)⁻¹ *
    (starRingEnd ℂ) (f n) * physicalBarePatternScalar V C ζ K aux L R *
    g t * ((physicalVertexWeight L q n * physicalVertexWeight R q t : ℝ) : ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mellin_root_sum_fixed
    {G I : Type*} [Fintype G] [DecidableEq G] {P : G → Finset ℕ} {J ell : ℕ}
    (V : G → ℝ) (patterns : Finset I) (C : I → G → Finset (Fin J))
    (q : ℝ) (ζ : I → ℝ) (k : I → ℤ)
    (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (positions : Finset ℤ) (f g : ℤ → ℂ) (Ψ : ℝ → ℂ) (Z : ℝ) :
    physicalMellinRootCorrelation V patterns C q ζ k K positions f g Ψ Z =
      ∑ i ∈ patterns, ∑ aux : PhysicalAuxLabels P (C i),
        physicalFixedRootCorrelation V (C i) q (ζ i) (k i) (K i) aux positions f g Ψ Z := by
  unfold physicalMellinRootCorrelation physicalFixedRootCorrelation
  simp only [← mul_sum]
  congr 1
  conv_lhs =>
    arg 2
    ext x
    rw [sum_comm]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  conv_lhs =>
    arg 2
    ext x
    rw [sum_comm]
  rw [sum_comm]
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem endpoint_four_finite_cutoff_transform (S D A B C : Finset ℕ)
    (δ α β γ F : ℕ → ℂ)
    (hD : ∀ d ∈ D, 0 < d) (hA : ∀ a ∈ A, 0 < a)
    (hB : ∀ b ∈ B, 0 < b) (hC : ∀ c ∈ C, 0 < c)
    (hδ : ∀ d, d ∉ D → δ d = 0) (hα : ∀ a, a ∉ A → α a = 0)
    (hβ : ∀ b, b ∉ B → β b = 0) (hγ : ∀ c, c ∉ C → γ c = 0) :
    (∑ n ∈ S, endpointFourConvolution δ α β γ n * F n) =
      ∑ d ∈ D, ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C,
        if d * a * b * c ∈ S then δ d * α a * β b * γ c * F (d*a*b*c) else 0 := by
  classical
  let U := S ∪ ((((D ×ˢ A) ×ˢ B) ×ˢ C).image
    (fun x => x.1.1.1 * x.1.1.2 * x.1.2 * x.2))
  have hSU : S ⊆ U := subset_union_left
  calc
    _ = ∑ n ∈ S, endpointFourConvolution δ α β γ n * (if n ∈ S then F n else 0) := by
      apply sum_congr rfl
      intro n hn
      rw [if_pos hn]
    _ = ∑ n ∈ U, endpointFourConvolution δ α β γ n * (if n ∈ S then F n else 0) := by
      apply sum_subset hSU
      intro n _ hn
      rw [if_neg hn, mul_zero]
    _ = ∑ d ∈ D, ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C,
        δ d * α a * β b * γ c * (if d*a*b*c ∈ S then F (d*a*b*c) else 0) := by
      apply endpoint_four_finite_transform U D A B C δ α β γ _ hD hA hB hC hδ hα hβ hγ
      intro d hd a ha b hb c hc
      exact mem_union_right S (mem_image.mpr
        ⟨(((d,a),b),c), mem_product.mpr
          ⟨mem_product.mpr ⟨mem_product.mpr ⟨hd,ha⟩,hb⟩,hc⟩, rfl⟩)
    _ = _ := by simp only [mul_ite, mul_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem endpoint_four_bounded_cutoff_transform (S : Finset ℕ) (N : ℕ)
    (hS : ∀ n ∈ S, n ≤ N) (δ α β γ F : ℕ → ℂ) :
    (∑ n ∈ S, endpointFourConvolution δ α β γ n * F n) =
      ∑ d ∈ Icc 1 N, ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ c ∈ Icc 1 N,
        if d*a*b*c ∈ S then δ d * α a * β b * γ c * F (d*a*b*c) else 0 := by
  classical
  calc
    _ = ∑ n ∈ S,
        endpointFourConvolution (fun d => if d ∈ Icc 1 N then δ d else 0)
          (fun a => if a ∈ Icc 1 N then α a else 0)
          (fun b => if b ∈ Icc 1 N then β b else 0)
          (fun c => if c ∈ Icc 1 N then γ c else 0) n * F n := by
      apply sum_congr rfl
      intro n hn
      rw [endpoint_four_convolution_truncate δ α β γ (hS n hn)]
    _ = ∑ d ∈ Icc 1 N, ∑ a ∈ Icc 1 N, ∑ b ∈ Icc 1 N, ∑ c ∈ Icc 1 N,
        if d*a*b*c ∈ S then
          (if d ∈ Icc 1 N then δ d else 0) * (if a ∈ Icc 1 N then α a else 0) *
          (if b ∈ Icc 1 N then β b else 0) * (if c ∈ Icc 1 N then γ c else 0) *
            F (d*a*b*c) else 0 := by
      apply endpoint_four_finite_cutoff_transform
      all_goals first | (intro n hn; exact (mem_Icc.mp hn).1) |
        (intro n hn; exact if_neg hn)
    _ = _ := by
      apply sum_congr rfl
      intro d hd
      apply sum_congr rfl
      intro a ha
      apply sum_congr rfl
      intro b hb
      apply sum_congr rfl
      intro c hc
      rw [if_pos hd, if_pos ha, if_pos hb, if_pos hc]
end Bounty
end
section
open MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_mellin_weighted_energy_truncation (S : Finset ℕ) (a : ℕ → ℂ)
    {h R : ℝ} (hh : 0 < h) {j : ℕ} (hj : 2 ≤ j) :
    (∫ t : ℝ, (1+|h*t|)^(-(j:ℝ))*‖localMellinPolynomial S a t‖^2) ≤
      (∫ t in {t : ℝ | |t| ≤ R}, ‖localMellinPolynomial S a t‖^2) +
      (∫ t in {t : ℝ | R < |t|}, (1+|h*t|)^(-(j:ℝ))*‖localMellinPolynomial S a t‖^2) := by
  have hi := local_mellin_weighted_energy_integrable S a hh
    (show (1:ℝ)<j by exact_mod_cast (by omega : 1<j))
  have hs : MeasurableSet {t : ℝ | |t| ≤ R} :=
    (isClosed_le continuous_abs continuous_const).measurableSet
  have hset : {t : ℝ | |t| ≤ R} = Set.Icc (-R) R := by
    ext t
    exact (abs_le : |t| ≤ R ↔ -R ≤ t ∧ t ≤ R)
  have he : IntegrableOn (fun t => ‖localMellinPolynomial S a t‖^2) {t : ℝ | |t| ≤ R} := by
    rw [hset]
    exact ((local_mellin_polynomial_continuous S a).norm.pow 2).integrableOn_Icc
  have hsplit := integral_add_compl hs hi
  have hcompl : {t : ℝ | |t| ≤ R}ᶜ = {t : ℝ | R < |t|} := by ext t; simp
  rw [hcompl] at hsplit
  rw [← hsplit]
  apply Erdos1057Adapter.rootAddLeAdd _ le_rfl
  apply setIntegral_mono_on hi.integrableOn he hs
  intro t ht
  have hw : (1+|h*t|)^(-(j:ℝ)) ≤ 1 := by
    apply Real.rpow_le_one_of_one_le_of_nonpos
    · have : 0 ≤ |h*t| := abs_nonneg _
      linarith
    · exact neg_nonpos.mpr (Nat.cast_nonneg j)
  simpa only [one_mul] using mul_le_mul_of_nonneg_right hw (sq_nonneg ‖localMellinPolynomial S a t‖)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem local_mellin_truncation_power_saving (A B D : ℝ) :
    ∃ j : ℕ, 2 ≤ j ∧ ∀ (L Y h : ℝ) (S : Finset ℕ) (a : ℕ → ℂ) (N : ℕ),
      16 ≤ L → 0 < Y → 0 < h → h⁻¹ ≤ Y →
      (∀ n ∈ S, 1 ≤ n ∧ n ≤ N) →
      (N:ℝ)*(1+Real.log N) ≤ Y*L^A →
      (∑ n ∈ S, ‖a n‖^2) ≤ Y*L^B →
      (∫ t : ℝ, (1+|h*t|)^(-(j:ℝ))*‖localMellinPolynomial S a t‖^2) ≤
        (∫ t in {t : ℝ | |t| ≤ L/h}, ‖localMellinPolynomial S a t‖^2)+Y^2*L^(-D) := by
  obtain ⟨j,hj,htail⟩ := local_mellin_tail_power_saving A B D
  refine ⟨j,hj,?_⟩
  intro L Y h S a N hL hY hh hhi hS hN hE
  exact (local_mellin_weighted_energy_truncation S a hh (R := L/h) hj).trans
    (Erdos1057Adapter.rootAddLeAdd le_rfl (htail L Y h S a N hL hY hh hhi hS hN hE))
end Bounty
end
section
open MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem integral_centered_interval (f : ℝ → ℝ) (c w : ℝ) (hw : 0 ≤ w) :
    (∫ x in Set.Icc (c-w) (c+w), f x) =
      ∫ β in {β : ℝ | |β| ≤ w}, f (c+β) := by
  have hset : {β : ℝ | |β| ≤ w} = Set.Icc (-w) w := by
    ext β
    simp only [Set.mem_ofPred_eq, Set.mem_Icc, abs_le]
  rw [hset]
  simp_rw [integral_Icc_eq_integral_Ioc]
  rw [← intervalIntegral.integral_of_le (show c-w ≤ c+w by linarith),
    ← intervalIntegral.integral_of_le (show -w ≤ w by linarith),
    intervalIntegral.integral_comp_add_left]
  congr 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_fourier_centered_energy (S : Finset ℤ) (f : ℤ → ℂ)
    (hS : ∀ n ∈ S, 0 ≤ n) (c H : ℝ) (hH : 0 < H) :
    (∫ x in Set.Icc (c-1/H) (c+1/H), ‖finiteFourierSum S f x‖^2) =
      ∫ β in {β : ℝ | |β| ≤ 1/H},
        ‖localAdditivePolynomial (S.image Int.natAbs)
          (fun n => f n * fourier (n : ℤ) (c : AddCircle (1 : ℝ))) β‖^2 := by
  rw [integral_centered_interval _ c (1/H) (by positivity)]
  simp_rw [finite_fourier_eq_local_additive S f hS]
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Action
variable {I K J G : Type*} [Fintype G] [DecidableEq G]
  {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)] {M : G → ℕ}
  (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*) [∀ k c, Fintype (A k c)]
  (Δ D : ∀ k c, A k c → G → ℤ) (f : I → K)
  (ω : ∀ k c, A k c → ℝ) (μ : ∀ g, P g → ℝ) (q : J → ℝ) (ρ : ℝ) (V : G → ℝ)
end Action
end Bounty
end
section
open Finset MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_weight_add (t v x : ℝ) :
    harmonicMellinWeight (t + v) x = harmonicMellinWeight v x *
      Complex.exp (((Real.log x * t : ℝ) : ℂ) * Complex.I) := by
  unfold harmonicMellinWeight
  have he : Complex.I * (((t + v) * Real.log x : ℝ) : ℂ) =
      Complex.I * ((v * Real.log x : ℝ) : ℂ) +
        ((Real.log x * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [he, Complex.exp_add]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_polynomial_shifted_mean_square (S : Finset ℕ) (a : ℕ → ℂ)
    (N : ℕ) (T v : ℝ) (hT : 0 ≤ T)
    (hS : ∀ n ∈ S, 1 ≤ n ∧ n ≤ N) :
    (∫ t in Set.Icc (-T) T,
      ‖∑ n ∈ S, a n * harmonicMellinWeight (t + v) n‖ ^ 2) ≤
      (2*T + 4*(N : ℝ)*(1 + Real.log N)) *
        ∑ n ∈ S, ‖a n / (n : ℂ)‖ ^ 2 := by
  have hm := dirichlet_polynomial_mean_square S
    (fun n => a n * harmonicMellinWeight v n) N (-T) T (by linarith) hS
  rw [intervalIntegral.integral_of_le (by linarith), ← integral_Icc_eq_integral_Ioc] at hm
  rw [show T - -T = 2*T by ring] at hm
  calc
    _ = ∫ t in Set.Icc (-T) T,
        ‖∑ n ∈ S, (a n * harmonicMellinWeight v n) *
          Complex.exp (((Real.log (n : ℝ) * t : ℝ) : ℂ) * Complex.I)‖ ^ 2 := by
      apply setIntegral_congr_fun measurableSet_Icc
      intro t _
      simp only [harmonic_weight_add, mul_assoc]
    _ ≤ _ := hm
    _ = _ := by
      congr 1
      apply sum_congr rfl
      intro n hn
      rw [norm_mul, norm_harmonic_mellin_weight v (by exact_mod_cast (hS n hn).1),
        norm_div, Complex.norm_natCast]
      ring
end Bounty
end
end
