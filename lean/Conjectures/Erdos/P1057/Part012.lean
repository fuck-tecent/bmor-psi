import Conjectures.Erdos.P1057.Part011

section
namespace Bounty
open scoped Topology BigOperators
section
section
variable
  {q : ℕ}
  (hq : 0 < q)
  (χ : DirichletCharacter ℂ q)
  (S : Finset ℕ)
  (hS : ∀ p ∈ S, p.Prime)
include q hq χ S hS
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_reciprocal_prime_sum_sub_primitive_le
    {a : ℝ} (ha : 0 < a) (haS : ∀ p ∈ S, a ≤ (p : ℝ)) :
    ‖(∑ p ∈ S, (1 / (p : ℝ)) • χ (p : ZMod q)) -
      ∑ p ∈ S, (1 / (p : ℝ)) •
        χ.primitiveCharacter (p : ZMod χ.conductor)‖ ≤
      (q.primeFactors.card : ℝ) / a := by
  calc
    _ ≤ (1 / a) * (q.primeFactors.card : ℝ) :=
      norm_weighted_prime_sum_sub_primitive_le hq χ S hS (fun p => 1 / (p : ℝ))
        (by positivity : 0 ≤ 1 / a) (fun p hp => by positivity)
        (fun p hp => one_div_le_one_div_of_le ha (haS p hp))
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_reciprocal_prime_sum_sub_primitive_le_two_log
    {a : ℝ} (ha : 0 < a) (haS : ∀ p ∈ S, a ≤ (p : ℝ)) :
    ‖(∑ p ∈ S, (1 / (p : ℝ)) • χ (p : ZMod q)) -
      ∑ p ∈ S, (1 / (p : ℝ)) •
        χ.primitiveCharacter (p : ZMod χ.conductor)‖ ≤
      2 * Real.log q / a := by
  exact (norm_reciprocal_prime_sum_sub_primitive_le hq χ S hS ha haS).trans
    (div_le_div_of_nonneg_right (primeFactors_card_le_two_log hq) ha.le)
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reciprocal_prime_induction_error_absorbed {q x : ℝ}
    (hq : 1 ≤ q) (hx : 2 ≤ x) :
    2 * Real.log q / x ≤
      4 * x ^ (-(1 : ℝ) / 32) * (1 + Real.log q / Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlq : 0 ≤ Real.log q := Real.log_nonneg hq
  have hr : 0 < x ^ (-(1 : ℝ) / 32) := Real.rpow_pos_of_pos hx0 _
  have hp : x ^ ((31 : ℝ) / 32) = x * x ^ (-(1 : ℝ) / 32) := by
    calc
      _ = x ^ ((1 : ℝ) + (-(1 : ℝ) / 32)) := by norm_num
      _ = _ := by rw [Real.rpow_add hx0, Real.rpow_one]
  have hlog : Real.log x ≤ 2 * (x * x ^ (-(1 : ℝ) / 32)) := by
    have hh := Real.log_le_rpow_div hx0.le (by norm_num : (0 : ℝ) < 31 / 32)
    rw [hp] at hh
    have hxp : 0 ≤ x * x ^ (-(1 : ℝ) / 32) := by positivity
    linarith
  have hratio : Real.log x / x ≤ 2 * x ^ (-(1 : ℝ) / 32) :=
    (div_le_iff₀ hx0).mpr (by nlinarith [hlog])
  calc
    2 * Real.log q / x =
        (2 * (Real.log q / Real.log x)) * (Real.log x / x) := by
      field_simp
    _ ≤ (2 * (Real.log q / Real.log x)) * (2 * x ^ (-(1 : ℝ) / 32)) :=
      mul_le_mul_of_nonneg_left hratio (by positivity)
    _ ≤ _ := by nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_reciprocal_prime_sum_sub_primitive_le_decay {q : ℕ} (hq : 0 < q)
    (χ : DirichletCharacter ℂ q) (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime)
    {a : ℝ} (ha : 2 ≤ a) (haS : ∀ p ∈ S, a ≤ (p : ℝ)) :
    ‖(∑ p ∈ S, (1 / (p : ℝ)) • χ (p : ZMod q)) -
      ∑ p ∈ S, (1 / (p : ℝ)) •
        χ.primitiveCharacter (p : ZMod χ.conductor)‖ ≤
      4 * a ^ (-(1 : ℝ) / 32) * (1 + Real.log q / Real.log a) := by
  exact (norm_reciprocal_prime_sum_sub_primitive_le_two_log hq χ S hS
    (by linarith : 0 < a) haS).trans
      (reciprocal_prime_induction_error_absorbed (by exact_mod_cast hq) ha)
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_power_error_le_character_scale_linear {q x : ℝ}
    (hq : 1 ≤ q) (hx : 2 ≤ x) :
    2 * Real.sqrt x * Real.log x ≤
      2 * x ^ ((31 : ℝ) / 32) * Real.log (q * x) := by
  have hx0 : 0 < x := by linarith
  have hx1 : 1 ≤ x := by linarith
  have hlog : Real.log x ≤ Real.log (q * x) :=
    Real.log_le_log hx0 (by nlinarith)
  have hsqrt : Real.sqrt x ≤ x ^ ((31 : ℝ) / 32) := by
    rw [Real.sqrt_eq_rpow]
    exact Real.rpow_le_rpow_of_exponent_le hx1 (by norm_num)
  have hlog0 : 0 ≤ Real.log x := Real.log_nonneg hx1
  gcongr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primitive_twistedTheta_power_saving_linear_log
    (hZ : PrimitiveZeroFreeHalfPlane) :
    ∃ C : ℝ, 0 < C ∧ ∀ (χ : OAI.Ostmann.PrimitiveComplexCharacter) (x : ℝ),
      2 ≤ x → ‖twistedTheta χ.character x‖ ≤
        C * x ^ ((31 : ℝ) / 32) * Real.log ((χ.modulus : ℝ) * x) := by
  obtain ⟨C, hC, hbound⟩ := primitive_twistedPsi_power_saving hZ
  refine ⟨C + 2, by linarith, ?_⟩
  intro χ x hx
  have hq : (1 : ℝ) ≤ χ.modulus := by exact_mod_cast χ.positive
  have he := prime_power_error_le_character_scale_linear hq hx
  have ht := norm_twistedTheta_le χ.character (by linarith : 1 ≤ x) (hbound χ x hx)
  nlinarith
end
section
open Finset Classical
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def FiniteLocalInvariant {X : Type*} (R : X → X → Prop) (f : X → ℂ) : Prop :=
  ∀ x y, R x y → f y = f x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def FiniteCoordinateInvariant {I : Type*} [DecidableEq I] {X : I → Type*}
    (i : I) (R : X i → X i → Prop) (f : (∀ j, X j) → ℂ) : Prop :=
  ∀ x y, R (x i) y → f (Function.update x i y) = f x
section
variable
  {I : Type*}
  [sharedInstance1 : DecidableEq I]
  {X : I → Type*}
include I sharedInstance1 X
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_coordinate_invariant_slice  (i : I) (R : X i → X i → Prop)
    (f : (∀ j, X j) → ℂ) (hf : FiniteCoordinateInvariant i R f) (x : ∀ j, X j) :
    FiniteLocalInvariant R (fun y => f (Function.update x i y)) := by
  intro y z hyz
  have h := hf (Function.update x i y) z (by simpa using hyz)
  simpa only [Function.update_idem] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_coordinate_lift_preserves_other  (i j : I) (hij : i ≠ j) (R : X i → X i → Prop)
    (A : (X j → ℂ) → X j → ℂ) (f : (∀ k, X k) → ℂ)
    (hf : FiniteCoordinateInvariant i R f) :
    FiniteCoordinateInvariant i R (finiteCoordinateLift j A f) := by
  intro x y hxy
  simp only [finite_coordinate_lift_eq_update]
  have hsection : (fun z => f (Function.update (Function.update x i y) j z)) =
      (fun z => f (Function.update x j z)) := by
    funext z
    rw [Function.update_comm hij]
    apply hf
    simpa only [Function.update_of_ne hij] using hxy
  rw [hsection, Function.update_of_ne hij.symm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_coordinate_compose_preserves_absent  (i : I) (R : X i → X i → Prop)
    (A : ∀ j, (X j → ℂ) → X j → ℂ) (is : List I) (hi : i ∉ is)
    (f : (∀ j, X j) → ℂ) (hf : FiniteCoordinateInvariant i R f) :
    FiniteCoordinateInvariant i R (finiteCoordinateCompose A is f) := by
  induction is with
  | nil => exact hf
  | cons j js ih =>
    apply finite_coordinate_lift_preserves_other i j
    · intro hij
      exact hi (by simp [hij])
    · apply ih
      intro hmem
      exact hi (List.mem_cons_of_mem j hmem)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_coordinate_projected_lift_eq  (i : I) (R : X i → X i → Prop)
    (A P : (X i → ℂ) → X i → ℂ)
    (hP : ∀ g, FiniteLocalInvariant R g → P g = g)
    (f : (∀ j, X j) → ℂ) (hf : FiniteCoordinateInvariant i R f) :
    finiteCoordinateLift i (fun g => A (P g)) f = finiteCoordinateLift i A f := by
  funext x
  simp only [finite_coordinate_lift_eq_update]
  rw [hP _ (finite_coordinate_invariant_slice i R f hf x)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_coordinate_projected_compose_eq  (R : ∀ i, X i → X i → Prop)
    (A P : ∀ i, (X i → ℂ) → X i → ℂ)
    (hP : ∀ i g, FiniteLocalInvariant (R i) g → P i g = g)
    (is : List I) (his : is.Nodup) (f : (∀ i, X i) → ℂ)
    (hf : ∀ i, FiniteCoordinateInvariant i (R i) f) :
    finiteCoordinateCompose (fun i g => A i (P i g)) is f = finiteCoordinateCompose A is f := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨hi, htail⟩ := List.nodup_cons.mp his
    simp only [finiteCoordinateCompose, ih htail]
    apply finite_coordinate_projected_lift_eq i (R i) (A i) (P i) (hP i)
    exact finite_coordinate_compose_preserves_absent i (R i) A is hi f (hf i)
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def BoundedMemoryPermutationRelation {P Z : Type*} {t B : ℕ}
    (x y : BoundedOrderedState P Z t B) : Prop :=
  ∃ τ : Equiv.Perm (Fin x.2.1.val), y = (x.1, ⟨x.2.1, x.2.2 ∘ τ⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_local_memory_invariant_iff {P Z : Type*} {t B : ℕ}
    (f : BoundedOrderedState P Z t B → ℂ) :
    FiniteLocalInvariant BoundedMemoryPermutationRelation f ↔ BoundedOrderedSymmetric f := by
  constructor
  · intro h active N q τ
    exact h (active, ⟨N, q⟩) (active, ⟨N, q ∘ τ⟩) ⟨τ, rfl⟩
  · intro h x y hxy
    obtain ⟨τ, rfl⟩ := hxy
    exact h x.1 x.2.1 x.2.2 τ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem product_memory_symmetric_iff_coordinate {G : Type*} [DecidableEq G]
    {P Z : G → Type*} {t : G → ℕ} {B : ℕ}
    (f : ProductBoundedOrderedState P Z t B → ℂ) :
    ProductMemorySymmetric f ↔
      ∀ g : G, FiniteCoordinateInvariant
        (X := fun h => BoundedOrderedState (P h) (Z h) (t h) B) g
        (BoundedMemoryPermutationRelation (P := P g) (Z := Z g) (t := t g) (B := B)) f := by
  constructor
  · intro h g x y hxy
    obtain ⟨τ, rfl⟩ := hxy
    exact h x g τ
  · intro h x g τ
    exact h g x _ ⟨τ, rfl⟩
section
variable
  {G : Type*}
  [sharedInstance1 : DecidableEq G]
  {P Z : G → Type*}
  {t : G → ℕ}
  {B : ℕ}
  (A : ∀ g, (BoundedOrderedState (P g) (Z g) (t g) B → ℂ) →
      BoundedOrderedState (P g) (Z g) (t g) B → ℂ)
include G sharedInstance1 P Z t B A
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem product_memory_projected_compose_eq
    (is : List G) (his : is.Nodup) (f : ProductBoundedOrderedState P Z t B → ℂ)
    (hf : ProductMemorySymmetric f) :
    finiteCoordinateCompose (fun g h => A g (boundedMemorySymmetrize h)) is f =
      finiteCoordinateCompose A is f := by
  apply finite_coordinate_projected_compose_eq
    (fun g => BoundedMemoryPermutationRelation (P := P g) (Z := Z g) (t := t g) (B := B))
    A (fun _ => boundedMemorySymmetrize)
  · intro g h hh
    exact boundedMemorySymmetrize_eq_self h ((finite_local_memory_invariant_iff h).mp hh)
  · exact his
  · exact (product_memory_symmetric_iff_coordinate f).mp hf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem product_memory_projected_finset_eq
    (s : Finset G) (f : ProductBoundedOrderedState P Z t B → ℂ)
    (hf : ProductMemorySymmetric f) :
    finiteCoordinateFinsetAction (fun g h => A g (boundedMemorySymmetrize h)) s f =
      finiteCoordinateFinsetAction A s f := by
  exact product_memory_projected_compose_eq A s.toList s.nodup_toList f hf
end
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def unrestrictedEdgeEnergyBound (ρ v vmin vmax : ℝ) (T : ℕ) : ℝ :=
  unrestrictedEdgeRowBound ρ v vmin T ^ 2 * unrestrictedEdgeReversalBound vmin vmax T
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestrictedEdgeEnergyBound_nonneg (ρ v vmin vmax : ℝ) (T : ℕ) :
    0 ≤ unrestrictedEdgeEnergyBound ρ v vmin vmax T := by
  unfold unrestrictedEdgeEnergyBound unrestrictedEdgeReversalBound
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def unrestrictedProjectedOperator {P : Type*} [Fintype P]
    (n : P → ℕ) [∀ p, NeZero (n p)] (Δ D : ℤ) (μ : P → ℝ) (ρ V : ℝ)
    (t B : ℕ) (phase : UnrestrictedBoundedPhase n Δ D t B)
    (f : BoundedOrderedState P (UnrestrictedResidueParticle n) t B → ℂ) :=
  unrestrictedBoundedOperator n Δ D μ ρ V t B phase (boundedMemorySymmetrize f)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_projected_operator_energy_le {P : Type*} [Fintype P]
    (n : P → ℕ) [∀ p, NeZero (n p)] (Δ D : ℤ) (μ : P → ℝ)
    {ρ V v vmin vmax : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hv : 1 < v)
    (hvmin : 0 < vmin) (hVlo : vmin ≤ V) (hVhi : V ≤ vmax)
    (hμ : ∀ p, 0 ≤ μ p) (hmass : ∑ p, μ p ≤ 2)
    (t B T : ℕ) (ht : t ≤ T)
    (phase : UnrestrictedBoundedPhase n Δ D t B)
    (hphase : ∀ s stores promotions e fresh, ‖phase s stores promotions e fresh‖ ≤ 1)
    (f : BoundedOrderedState P (UnrestrictedResidueParticle n) t B → ℂ) :
    finiteWeightedEnergy (boundedOrderedStateWeight μ (unrestrictedResidueWeight μ))
      (unrestrictedProjectedOperator n Δ D μ ρ V t B phase f) ≤
    unrestrictedEdgeEnergyBound ρ v vmin vmax T *
      finiteWeightedEnergy (boundedOrderedStateWeight μ (unrestrictedResidueWeight μ)) f := by
  apply boundedMemorySymmetrize_transfer_energy_le μ (unrestrictedResidueWeight μ)
    hμ (fun z => hμ z.1) (unrestrictedEdgeEnergyBound_nonneg ρ v vmin vmax T)
    (unrestrictedBoundedOperator n Δ D μ ρ V t B phase)
  intro g hg
  exact unrestricted_bounded_operator_energy_le n Δ D μ hρ0 hρ1 hv hvmin hVlo hVhi
    hμ hmass t B T ht phase hphase g hg
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateSmallPSet (s L X : ℝ) : Finset ℕ := by
  classical
  exact (Iio ⌈X⌉₊).filter (fun n => n ∈
    Nat.factoredNumbers ((candidatePIndices s L).biUnion (candidatePBand (s * L))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_candidateSmallPSet_iff (s L X : ℝ) (n : ℕ) :
    n ∈ candidateSmallPSet s L X ↔ (n : ℝ) < X ∧
      n ∈ Nat.factoredNumbers ((candidatePIndices s L).biUnion (candidatePBand (s * L))) := by
  classical
  simp only [candidateSmallPSet, mem_filter, mem_Iio, Nat.lt_ceil]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_small_P_set_nonzero {s L X : ℝ} {n : ℕ}
    (hn : n ∈ candidateSmallPSet s L X) : n ≠ 0 :=
  Nat.ne_zero_of_mem_factoredNumbers ((mem_candidateSmallPSet_iff s L X n).mp hn).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_small_P_set_log_bound {s L κ : ℝ} {n : ℕ}
    (hn : n ∈ candidateSmallPSet s L (Real.exp (κ * L))) : Real.log n < κ * L := by
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero (candidate_small_P_set_nonzero hn)
  exact (Real.log_lt_iff_lt_exp hn0).mpr ((mem_candidateSmallPSet_iff s L _ n).mp hn).1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_small_P_mass_eq_finite_sum (s L q X : ℝ) :
    candidateSmallPHarmonicMass s L q X =
      ∑ n ∈ candidateSmallPSet s L X, candidatePHarmonicTerm s L q n := by
  classical
  let P := (candidatePIndices s L).biUnion (candidatePBand (s * L))
  let S := candidateSmallPSet s L X
  let T : Finset (Nat.factoredNumbers P) := S.subtype (fun n => n ∈ Nat.factoredNumbers P)
  have hcut : ∀ n ∈ T, (n.val : ℝ) < X := by
    intro n hn
    exact ((mem_candidateSmallPSet_iff s L X n.val).mp (mem_subtype.mp hn)).1
  change (∑' n : Nat.factoredNumbers P, if (n.val : ℝ) < X then candidatePHarmonicTerm s L q n.val else 0) = _
  calc
    _ = ∑ n ∈ T, if (n.val : ℝ) < X then candidatePHarmonicTerm s L q n.val else 0 := by
      apply tsum_eq_sum
      intro n hn
      have hnot : ¬(n.val : ℝ) < X := by
        intro h
        apply hn
        exact mem_subtype.mpr ((mem_candidateSmallPSet_iff s L X n.val).mpr ⟨h, n.property⟩)
      simp only [if_neg hnot]
    _ = ∑ n ∈ T, candidatePHarmonicTerm s L q n.val :=
      sum_congr rfl (fun n hn => if_pos (hcut n hn))
    _ = ∑ n ∈ S, candidatePHarmonicTerm s L q n := by
      apply sum_subtype_of_mem
      intro n hn
      exact ((mem_candidateSmallPSet_iff s L X n).mp hn).2
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def arithmeticProductWindow (p : ℕ) (X : ℝ) : Finset ℕ :=
  (Iic ⌊16 * X⌋₊).filter (fun n => X < (p * n : ℕ) ∧ (p * n : ℕ) ≤ 16 * X)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_arithmeticProductWindow_iff {p n : ℕ} (hp : p ≠ 0) (X : ℝ) :
    n ∈ arithmeticProductWindow p X ↔ X < (p * n : ℕ) ∧ (p * n : ℕ) ≤ 16 * X := by
  simp only [arithmeticProductWindow, mem_filter, mem_Iic]
  constructor
  · exact And.right
  · intro h
    refine ⟨Nat.le_floor ?_, h⟩
    have hn : n ≤ p * n := Nat.le_mul_of_pos_left n (Nat.pos_of_ne_zero hp)
    exact (by exact_mod_cast hn : (n : ℝ) ≤ (p * n : ℕ)).trans h.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordered_slot_arithmetic_window_sum {I : Type*} [Fintype I] [DecidableEq I]
    (choices : I → Finset ℕ) (N : ℝ) {p : ℕ} (hp : p ≠ 0) (X : ℝ) :
    (∑ n ∈ arithmeticProductWindow p X, orderedSlotWeight choices N n) =
      ∑ x : ∀ i, choices i,
        if X < (p * orderedSlotProduct choices x : ℕ) ∧
          (p * orderedSlotProduct choices x : ℕ) ≤ 16 * X then 1 / N else 0 := by
  rw [ordered_slot_weight_window_sum]
  simp only [mem_arithmeticProductWindow_iff hp]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordered_slot_arithmetic_window_split {I : Type*} [Fintype I] [DecidableEq I]
    (choices : I → Finset ℕ) (i : I) (N : ℝ) {p : ℕ} (hp : p ≠ 0) (X : ℝ) :
    (∑ n ∈ arithmeticProductWindow p X, orderedSlotWeight choices N n) =
      ∑ y : ∀ j : {j : I // j ≠ i}, choices j.val,
        ((primeProductWindow (choices i)
          ((p * orderedSlotProduct (fun j : {j : I // j ≠ i} => choices j.val) y : ℕ) : ℝ) X).card : ℝ) / N := by
  rw [ordered_slot_arithmetic_window_sum choices N hp X]
  exact (by
    classical
    rw [ordered_slot_sum_test_split choices i
      (fun n => if X < (p * n : ℕ) ∧ (p * n : ℕ) ≤ 16 * X then 1 / N else 0)]
    rw [sum_comm]
    apply sum_congr rfl
    intro y _
    rw [primeProductWindow_card_eq_sum, sum_div]
    apply sum_congr rfl
    intro a _
    have heq : ((p * (a.val *
        orderedSlotProduct (fun j : {j : I // j ≠ i} => choices j.val) y) : ℕ) : ℝ) =
        (a.val : ℝ) * ((p * orderedSlotProduct (fun j : {j : I // j ≠ i} => choices j.val) y : ℕ) : ℝ) := by
      simp only [Nat.cast_mul]
      ring
    rw [heq]
    split_ifs <;> simp
  )
end
section
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_shared_compatible_symm {G : Type*} {P : G → Finset ℕ} {J ell : ℕ}
    (C : G → Finset (Fin J)) {source target : RepeatedBigLists P J ell}
    (h : repeatedBigSharedCompatible C source target) :
    repeatedBigSharedCompatible C target source := fun g j hj => (h g j hj).symm
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  {P : G → Finset ℕ}
  {J ell : ℕ}
  (V : G → ℝ)
include G sharedInstance1 P J ell V
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_active_target_mass_balance  (b : ∀ g, P g → ℝ)
    (C : G → Finset (Fin J)) {source target : RepeatedBigLists P J ell}
    (h : repeatedBigSharedCompatible C source target) :
    repeatedBigActiveMass V b source * repeatedBigTargetMass V b C target =
      repeatedBigActiveMass V b target * repeatedBigTargetMass V b C source := by
  let shared (L : RepeatedBigLists P J ell) : ℝ :=
    ∏ g, ∏ s ∈ physicalSharedSlots (ell := ell) (C g), tiltedPhysicalBirthLaw V g (b g) (L g s)
  have hsplit (L : RepeatedBigLists P J ell) :
      repeatedBigActiveMass V b L = shared L * repeatedBigTargetMass V b C L := by
    rw [repeated_big_target_mass_physical]
    unfold repeatedBigActiveMass shared physicalUnsharedSlots
    rw [← prod_mul_distrib]
    apply prod_congr rfl
    intro g hg
    exact (prod_mul_prod_compl _ _).symm
  have hshared : shared source = shared target := by
    apply prod_congr rfl
    intro g hg
    apply prod_congr rfl
    intro s hs
    obtain ⟨j, hj, rfl⟩ := mem_map.mp hs
    change tiltedPhysicalBirthLaw V g (b g) (source g (Sum.inl j)) =
      tiltedPhysicalBirthLaw V g (b g) (target g (Sum.inl j))
    rw [h g j (mem_sdiff.mp hj).2]
  rw [hsplit source, hsplit target, hshared]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_kernel_weighted_transpose  (b : ∀ g, P g → ℝ)
    (C : G → Finset (Fin J)) (ζ : ℝ)
    (K : RepeatedBigLists P J ell → RepeatedBigLists P J ell → PhysicalAuxLabels P C → ℂ)
    (aux : PhysicalAuxLabels P C) (source target : RepeatedBigLists P J ell) :
    (repeatedBigActiveMass V b source : ℂ) * repeatedBigKernel V b C ζ K aux source target =
      (repeatedBigActiveMass V b target : ℂ) *
        repeatedBigKernel V b C ζ (fun x y a => K y x a) aux target source := by
  have hs : repeatedBigSharedCompatible C source target ↔
      repeatedBigSharedCompatible C target source :=
    ⟨repeated_big_shared_compatible_symm C, repeated_big_shared_compatible_symm C⟩
  by_cases h : repeatedBigSharedCompatible C source target ∧
      repeatedBigAuxAvoids C aux source ∧ repeatedBigAuxAvoids C aux target
  · have hr : repeatedBigSharedCompatible C target source ∧
        repeatedBigAuxAvoids C aux target ∧ repeatedBigAuxAvoids C aux source :=
      ⟨hs.mp h.1, h.2.2, h.2.1⟩
    simp only [repeatedBigKernel]
    rw [if_pos h, if_pos hr]
    rw [← repeated_big_D_eq_of_shared C h.1 aux]
    have hm := congrArg (fun x : ℝ => (x : ℂ))
      (repeated_big_active_target_mass_balance V b C h.1)
    push_cast at hm ⊢
    linear_combination (physicalAuxMass V C aux : ℂ) * K source target aux *
      physicalPhase ζ (repeatedBigD C source aux) * hm
  · have hr : ¬ (repeatedBigSharedCompatible C target source ∧
        repeatedBigAuxAvoids C aux target ∧ repeatedBigAuxAvoids C aux source) := by
      rintro ⟨hc, ht, hs'⟩
      exact h ⟨hs.mpr hc, hs', ht⟩
    simp [repeatedBigKernel, h, hr]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_untilted_active_mass_nonneg  (hV : ∀ g, 0 ≤ V g)
    (source : RepeatedBigLists P J ell) :
    0 ≤ repeatedBigActiveMass V (fun _ _ => 1) source := by
  unfold repeatedBigActiveMass
  apply prod_nonneg
  intro g hg
  apply prod_nonneg
  intro s hs
  simpa only [tiltedPhysicalBirthLaw, div_one] using physical_label_law_nonneg V hV g (source g s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_untilted_kernel_weighted_norm_reverse  (hV : ∀ g, 0 ≤ V g)
    (C : G → Finset (Fin J)) (ζ : ℝ)
    (K : RepeatedBigLists P J ell → RepeatedBigLists P J ell → PhysicalAuxLabels P C → ℂ)
    (aux : PhysicalAuxLabels P C) (source target : RepeatedBigLists P J ell) :
    repeatedBigActiveMass V (fun _ _ => 1) source *
        ‖repeatedBigKernel V (fun _ _ => 1) C ζ K aux source target‖ =
      repeatedBigActiveMass V (fun _ _ => 1) target *
        ‖repeatedBigKernel V (fun _ _ => 1) C ζ (fun x y a => K y x a) aux target source‖ := by
  have h := congrArg norm (repeated_big_kernel_weighted_transpose V (fun _ _ => 1) C ζ K aux source target)
  simpa only [norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (repeated_big_untilted_active_mass_nonneg V hV source),
    abs_of_nonneg (repeated_big_untilted_active_mass_nonneg V hV target)] using h
end
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reciprocal_character_shell_scale_le {q x C : ℝ}
    (hq : 1 ≤ q) (hx : 2 ≤ x) (hC : 0 ≤ C) :
    2 * (1 / (x * Real.log x)) *
      (C * (2 * x) ^ ((31 : ℝ) / 32) * Real.log (q * (2 * x))) ≤
    8 * C * x ^ (-(1 : ℝ) / 32) * (1 + Real.log q / Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hq0 : 0 < q := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlq : 0 ≤ Real.log q := Real.log_nonneg hq
  have hltwo : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hp : (2 : ℝ) ^ ((31 : ℝ) / 32) ≤ 2 :=
    Real.rpow_le_self_of_one_le (by norm_num) (by norm_num)
  have hxpow : x ^ ((31 : ℝ) / 32) = x * x ^ (-(1 : ℝ) / 32) := by
    calc
      _ = x ^ ((1 : ℝ) + (-(1 : ℝ) / 32)) := by norm_num
      _ = x ^ (1 : ℝ) * x ^ (-(1 : ℝ) / 32) := Real.rpow_add hx0 _ _
      _ = _ := by rw [Real.rpow_one]
  have hl : Real.log (q * (2 * x)) ≤ 2 * (Real.log x + Real.log q) := by
    rw [Real.log_mul hq0.ne' (by positivity), Real.log_mul (by norm_num) hx0.ne']
    linarith
  have hratio : Real.log (q * (2 * x)) / Real.log x ≤
      2 * (1 + Real.log q / Real.log x) := by
    apply (div_le_iff₀ hlx).mpr
    calc
      _ ≤ 2 * (Real.log x + Real.log q) := hl
      _ = _ := by field_simp
  have hr0 : 0 ≤ Real.log (q * (2 * x)) / Real.log x := by
    apply div_nonneg _ hlx.le
    exact Real.log_nonneg (by nlinarith)
  calc
    _ = (2 * C * (2 : ℝ) ^ ((31 : ℝ) / 32) * x ^ (-(1 : ℝ) / 32)) *
        (Real.log (q * (2 * x)) / Real.log x) := by
      rw [Real.mul_rpow (by norm_num) hx0.le, hxpow]
      field_simp
    _ ≤ (2 * C * 2 * x ^ (-(1 : ℝ) / 32)) *
        (2 * (1 + Real.log q / Real.log x)) := by
      have hfirst : 2 * C * (2 : ℝ) ^ ((31 : ℝ) / 32) * x ^ (-(1 : ℝ) / 32) ≤
          2 * C * 2 * x ^ (-(1 : ℝ) / 32) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by positivity))
          (Real.rpow_nonneg hx0.le _)
      exact mul_le_mul hfirst hratio hr0 (by positivity)
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reciprocal_prime_partial_dyadic_shell_bound {q : ℕ}
    (χ : DirichletCharacter ℂ q) (hq : 0 < q) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ z : ℝ, 2 ≤ z → ‖twistedTheta χ z‖ ≤
      C * z ^ ((31 : ℝ) / 32) * Real.log ((q : ℝ) * z))
    {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) (hy : y ≤ 2 * x) :
    ‖∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime,
      (1 / (p : ℝ)) • χ (p : ZMod q)‖ ≤
      8 * C * x ^ (-(1 : ℝ) / 32) * (1 + Real.log q / Real.log x) := by
  have hx0 : 0 < x := by linarith
  have hy0 : 0 ≤ y := by linarith
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  let B := C * (2 * x) ^ ((31 : ℝ) / 32) * Real.log ((q : ℝ) * (2 * x))
  have hB : 0 ≤ B := by
    have hl : 0 ≤ Real.log ((q : ℝ) * (2 * x)) := Real.log_nonneg (by nlinarith)
    positivity
  have hm : 2 ≤ ⌊x⌋₊ := by
    apply Nat.le_floor
    norm_num
    exact hx
  have hprefix : ∀ k ∈ Finset.Icc ⌊x⌋₊ ⌊y⌋₊, ‖twistedTheta χ k‖ ≤ B := by
    intro k hk
    obtain ⟨hmk, hkn⟩ := Finset.mem_Icc.mp hk
    have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hm.trans hmk
    have hkx : (k : ℝ) ≤ 2 * x := ((Nat.le_floor_iff hy0).mp hkn).trans hy
    have hl : 0 ≤ Real.log ((q : ℝ) * k) := Real.log_nonneg (by nlinarith)
    apply (hbound k hk2).trans
    dsimp [B]
    gcongr
  exact (norm_reciprocal_prime_sum_real_Ioc_le χ hx hB hprefix).trans
    (reciprocal_character_shell_scale_le hq1 hx hC)
end
section
open Finset Classical
section
variable {G : Type*} [Fintype G] [DecidableEq G]
  {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
  (Δ D : G → ℤ) (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ)
  (t : G → ℕ) (B : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def unrestrictedProductOperator
    (phase : ∀ g, UnrestrictedBoundedPhase (n g) (Δ g) (D g) (t g) B)
    (groups : Finset G)
    (f : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t B → ℂ) :=
  finiteCoordinateFinsetAction
    (fun g => unrestrictedBoundedOperator (n g) (Δ g) (D g) (μ g) ρ (V g) (t g) B (phase g))
    groups f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def unrestrictedProjectedProductOperator
    (phase : ∀ g, UnrestrictedBoundedPhase (n g) (Δ g) (D g) (t g) B)
    (groups : Finset G)
    (f : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t B → ℂ) :=
  finiteCoordinateFinsetAction
    (fun g => unrestrictedProjectedOperator (n g) (Δ g) (D g) (μ g) ρ (V g) (t g) B (phase g))
    groups f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def unrestrictedCutoffProductOperator
    (phase : ∀ g, UnrestrictedBoundedPhase (n g) (Δ g) (D g) (t g) B)
    (groups : Finset G)
    (f : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t B → ℂ) :=
  productMemoryCutoff
    (unrestrictedProductOperator n Δ D μ ρ V t B phase groups (productMemoryCutoff f))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [Fintype G] in
theorem unrestricted_projected_product_eq_of_symmetric
    (phase : ∀ g, UnrestrictedBoundedPhase (n g) (Δ g) (D g) (t g) B)
    (groups : Finset G)
    (f : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t B → ℂ)
    (hf : ProductMemorySymmetric f) :
    unrestrictedProjectedProductOperator n Δ D μ ρ V t B phase groups f =
      unrestrictedProductOperator n Δ D μ ρ V t B phase groups f := by
  exact product_memory_projected_finset_eq
    (fun g => unrestrictedBoundedOperator (n g) (Δ g) (D g) (μ g) ρ (V g) (t g) B (phase g))
    groups f hf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_product_energy_le
    {v vmin vmax : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hv : 1 < v)
    (hvmin : 0 < vmin) (hVlo : ∀ g, vmin ≤ V g) (hVhi : ∀ g, V g ≤ vmax)
    (hμ : ∀ g p, 0 ≤ μ g p) (hmass : ∀ g, ∑ p, μ g p ≤ 2)
    (T : ℕ) (ht : ∀ g, t g ≤ T)
    (phase : ∀ g, UnrestrictedBoundedPhase (n g) (Δ g) (D g) (t g) B)
    (hphase : ∀ g s stores promotions e fresh, ‖phase g s stores promotions e fresh‖ ≤ 1)
    (groups : Finset G)
    (f : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t B → ℂ)
    (hf : ProductMemorySymmetric f) :
    finiteWeightedEnergy (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
      (unrestrictedProductOperator n Δ D μ ρ V t B phase groups f) ≤
    unrestrictedEdgeEnergyBound ρ v vmin vmax T ^ groups.card *
      finiteWeightedEnergy (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g))) f := by
  rw [← unrestricted_projected_product_eq_of_symmetric n Δ D μ ρ V t B phase groups f hf]
  exact (by
    have h := finite_coordinate_finset_energy_le
      (fun g => boundedOrderedStateWeight (μ g) (unrestrictedResidueWeight (μ g)))
      (fun g s => boundedOrderedStateWeight_nonneg (μ g) (unrestrictedResidueWeight (μ g))
        (hμ g) (fun z => hμ g z.1) s)
      (fun g => unrestrictedProjectedOperator (n g) (Δ g) (D g) (μ g) ρ (V g) (t g) B (phase g))
      (fun _ => unrestrictedEdgeEnergyBound ρ v vmin vmax T)
      (fun _ => unrestrictedEdgeEnergyBound_nonneg ρ v vmin vmax T)
      (fun g f => unrestricted_projected_operator_energy_le (n g) (Δ g) (D g) (μ g)
        hρ0 hρ1 hv hvmin (hVlo g) (hVhi g) (hμ g) (hmass g) (t g) B T (ht g)
        (phase g) (hphase g) f) groups f
    simpa only [prod_const, finiteWeightedEnergy, finiteProductWeight, productMemoryWeight,
      unrestrictedProjectedProductOperator] using h
  )
end
end
section
open Finset Filter
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_prefix_rest_mass_eq_tuple_sum (c L eps : ℝ) (r jStar J : ℕ) (hr : 0 < r) :
    candidatePrefixRestHarmonicMass c L eps r jStar J hr =
      ∑ y : ∀ slot, candidatePrefixRestChoices c L eps r jStar J hr slot,
        (1 / (orderedSlotProduct (candidatePrefixRestChoices c L eps r jStar J hr) y : ℝ)) /
          ((r.factorial : ℝ)^(candidateQIndices c L).card) := by
  exact ordered_slot_harmonic_eq_tuple_sum _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_rest_tuple_complete (c L eps : ℝ) (r jStar J : ℕ) (hr : 0 < r)
    (p0 : candidatePrefixChoices c L eps r jStar J (candidateFreeSlot c L r hr))
    (y : ∀ slot, candidatePrefixRestChoices c L eps r jStar J hr slot) :
    ∃ x : (candidateQIndices c L) × Fin r → ℕ,
      (∀ slot, x slot ∈ candidatePrefixChoices c L eps r jStar J slot) ∧
      candidateRestProduct c L r hr x =
        orderedSlotProduct (candidatePrefixRestChoices c L eps r jStar J hr) y := by
  classical
  let x := fun slot => if h : slot = candidateFreeSlot c L r hr then p0.val else (y ⟨slot, h⟩).val
  refine ⟨x, ?_, ?_⟩
  · intro slot
    by_cases h : slot = candidateFreeSlot c L r hr
    · subst slot
      simpa only [x, dif_pos rfl] using p0.property
    · simpa only [x, dif_neg h, candidatePrefixRestChoices] using (y ⟨slot, h⟩).property
  · unfold candidateRestProduct orderedSlotProduct
    apply prod_congr rfl
    intro slot _
    simp only [x, dif_neg slot.property]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_rest_tuple_nonzero {c L eps : ℝ} {r jStar J : ℕ} (hr : 0 < r)
    (hcL : 0 ≤ c * L) (heps1 : eps ≤ 1/10) (hJ : J < jStar)
    (y : ∀ slot, candidatePrefixRestChoices c L eps r jStar J hr slot) :
    orderedSlotProduct (candidatePrefixRestChoices c L eps r jStar J hr) y ≠ 0 := by
  apply prod_ne_zero_iff.mpr
  intro slot _
  exact candidate_Q_slot_nonzero c L r jStar slot.val
    (candidatePrefixChoices_subset hcL heps1 hJ slot.val (y slot).property)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_rest_tuple_log_window {c eps : ℝ} {r J : ℕ}
    (hc : 0 < c) (hr : 0 < r) (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1/10)
    (hcenter : (11/5 : ℝ) * (r : ℝ) * c = 1)
    (hepsr : eps * (r : ℝ) ≤ 1/400) (hJ : 1000 * (r : ℝ) ≤ 2^J) :
    ∀ᶠ L : ℝ in atTop, ∀ jStar : ℕ, J < jStar →
      ∀ y : ∀ slot, candidatePrefixRestChoices c L eps r jStar J hr slot,
      ∀ p ∈ candidateSmallPSet c L (Real.exp ((c / 100) * L)),
      c * L ≤ Real.log (Real.exp L /
        ((p * orderedSlotProduct (candidatePrefixRestChoices c L eps r jStar J hr) y : ℕ) : ℝ)) ∧
      Real.log (Real.exp L /
        ((p * orderedSlotProduct (candidatePrefixRestChoices c L eps r jStar J hr) y : ℕ) : ℝ)) + Real.log 16 ≤
          (6/5 : ℝ) * c * L := by
  classical
  obtain ⟨v, V, hv, _, hband⟩ := exists_candidateQBands_bounds hc
  filter_upwards [eventually_candidate_remainder_log_window hc hr heps0 heps1 hcenter hepsr hJ,
    hband] with L hwindow hb
  intro jStar hJstar y p hp
  have hzero : 0 ∈ candidateQIndices c L := by simp [candidateQIndices]
  have hlower := (hb.2.2 0 hzero).2.2.1
  have hne : (candidateQBand (c * L) 0).Nonempty := by
    by_contra hn
    rw [not_nonempty_iff_eq_empty.mp hn, sum_empty] at hlower
    linarith
  obtain ⟨p0, hp0⟩ := hne
  have hp0' : p0 ∈ candidatePrefixChoices c L eps r jStar J (candidateFreeSlot c L r hr) := by
    rw [candidate_prefix_free_choice c L eps r jStar J hr hJstar]
    exact hp0
  obtain ⟨x, hx, hprod⟩ := candidate_rest_tuple_complete c L eps r jStar J hr ⟨p0, hp0'⟩ y
  have hpLog : Real.log p ≤ c * L / 100 := by
    have h := candidate_small_P_set_log_bound hp
    nlinarith
  have h := hwindow jStar hJstar x hx p (candidate_small_P_set_nonzero hp) hpLog
  rwa [hprod] at h
end
section
open Finset
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_untilted_target_mass_nonneg {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (hV : ∀ g, 0 ≤ V g)
    (C : G → Finset (Fin J)) (target : RepeatedBigLists P J ell) :
    0 ≤ repeatedBigTargetMass V (fun _ _ => 1) C target := by
  unfold repeatedBigTargetMass
  apply prod_nonneg
  intro g hg
  apply prod_nonneg
  intro s hs
  simpa only [tiltedPhysicalBirthLaw, div_one] using physical_label_law_nonneg V hV g (target g s.val)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_untilted_fresh_mass_sum {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (C : G → Finset (Fin J))
    (hV : ∀ g, 0 < V g) (hMass : ∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g) :
    (∑ fresh : RepeatedBigFresh P C ell, repeatedBigFreshMass V (fun _ _ => 1) C fresh) = 1 := by
  unfold repeatedBigFreshMass
  simp only [tiltedPhysicalBirthLaw, div_one]
  have hout := (Fintype.prod_sum
    (fun g (f : {s : PhysicalSlots J ell // repeatedBigUnshared C g s} → P g) =>
      ∏ s, physicalLabelLaw V g (f s))).symm
  rw [hout]
  apply prod_eq_one
  intro g hg
  rw [← Fintype.prod_sum]
  apply prod_eq_one
  intro s hs
  exact physical_label_law_sum V g (hV g) (hMass g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_untilted_compatible_target_mass_sum {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (C : G → Finset (Fin J))
    (hV : ∀ g, 0 < V g) (hMass : ∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g)
    (source : RepeatedBigLists P J ell) :
    (∑ target : RepeatedBigLists P J ell, if repeatedBigSharedCompatible C source target
      then repeatedBigTargetMass V (fun _ _ => 1) C target else 0) = 1 := by
  rw [← repeated_big_target_sum]
  simp_rw [repeated_big_fill_mass]
  exact repeated_big_untilted_fresh_mass_sum V C hV hMass
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_untilted_kernel_norm_le {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (C : G → Finset (Fin J))
    (hV : ∀ g, 0 ≤ V g) (ζ : ℝ)
    (K : RepeatedBigLists P J ell → RepeatedBigLists P J ell → PhysicalAuxLabels P C → ℂ)
    (B : ℝ) (hB : 0 ≤ B) (hK : ∀ x y a, ‖K x y a‖ ≤ B)
    (aux : PhysicalAuxLabels P C) (source target : RepeatedBigLists P J ell) :
    ‖repeatedBigKernel V (fun _ _ => 1) C ζ K aux source target‖ ≤
      physicalAuxMass V C aux * B *
        (if repeatedBigSharedCompatible C source target then
          repeatedBigTargetMass V (fun _ _ => 1) C target else 0) := by
  have ha := physical_aux_mass_nonneg V C hV aux
  have ht := repeated_big_untilted_target_mass_nonneg V hV C target
  unfold repeatedBigKernel
  by_cases h : repeatedBigSharedCompatible C source target ∧
      repeatedBigAuxAvoids C aux source ∧ repeatedBigAuxAvoids C aux target
  · rw [if_pos h, if_pos h.1, norm_mul, norm_mul, physical_phase_norm, mul_one, Complex.norm_real,
      Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ha ht)]
    calc
      _ ≤ (physicalAuxMass V C aux * repeatedBigTargetMass V (fun _ _ => 1) C target) * B :=
        mul_le_mul_of_nonneg_left (hK source target aux) (mul_nonneg ha ht)
      _ = _ := by ring
  · rw [if_neg h, norm_zero]
    by_cases hs : repeatedBigSharedCompatible C source target
    · rw [if_pos hs]
      exact mul_nonneg (mul_nonneg ha hB) ht
    · rw [if_neg hs, mul_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_untilted_kernel_row_bound {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (C : G → Finset (Fin J))
    (hV : ∀ g, 0 < V g) (hMass : ∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g)
    (ζ : ℝ)
    (K : RepeatedBigLists P J ell → RepeatedBigLists P J ell → PhysicalAuxLabels P C → ℂ)
    (B : ℝ) (hB : 0 ≤ B) (hK : ∀ x y a, ‖K x y a‖ ≤ B)
    (source : RepeatedBigLists P J ell) :
    (∑ aux, ∑ target, ‖repeatedBigKernel V (fun _ _ => 1) C ζ K aux source target‖) ≤ B := by
  calc
    _ ≤ ∑ aux : PhysicalAuxLabels P C, ∑ target : RepeatedBigLists P J ell,
        physicalAuxMass V C aux * B *
          (if repeatedBigSharedCompatible C source target then
            repeatedBigTargetMass V (fun _ _ => 1) C target else 0) := by
      exact sum_le_sum (fun aux _ => sum_le_sum (fun target _ =>
        repeated_big_untilted_kernel_norm_le V C (fun g => (hV g).le) ζ K B hB hK aux source target))
    _ = ∑ aux : PhysicalAuxLabels P C, physicalAuxMass V C aux * B := by
      simp_rw [← mul_sum, repeated_big_untilted_compatible_target_mass_sum V C hV hMass source, mul_one]
    _ = B := by rw [← sum_mul, physical_aux_mass_sum V C hV hMass, one_mul]
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reciprocal_character_profile_doubling {q x : ℝ} (hq : 1 ≤ q) (hx : 2 ≤ x) :
    (2 * x) ^ (-(1 : ℝ) / 32) * (1 + Real.log q / Real.log (2 * x)) ≤
      (2 : ℝ) ^ (-(1 : ℝ) / 32) *
        (x ^ (-(1 : ℝ) / 32) * (1 + Real.log q / Real.log x)) := by
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hlq : 0 ≤ Real.log q := Real.log_nonneg hq
  have hlogs : Real.log x ≤ Real.log (2 * x) := Real.log_le_log hx0 (by linarith)
  have hratio : Real.log q / Real.log (2 * x) ≤ Real.log q / Real.log x :=
    div_le_div_of_nonneg_left hlq hlx hlogs
  rw [Real.mul_rpow (by norm_num) hx0.le]
  calc
    _ ≤ ((2 : ℝ) ^ (-(1 : ℝ) / 32) * x ^ (-(1 : ℝ) / 32)) *
        (1 + Real.log q / Real.log x) := by gcongr
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reciprocal_prime_interval_bound_of_theta {q : ℕ}
    (χ : DirichletCharacter ℂ q) (hq : 0 < q) {C : ℝ} (hC : 0 ≤ C)
    (hbound : ∀ z : ℝ, 2 ≤ z → ‖twistedTheta χ z‖ ≤
      C * z ^ ((31 : ℝ) / 32) * Real.log ((q : ℝ) * z))
    {x y : ℝ} (hx : 2 ≤ x) (hxy : x ≤ y) :
    ‖∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime,
      (1 / (p : ℝ)) • χ (p : ZMod q)‖ ≤
      (8 * C / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 32))) *
        x ^ (-(1 : ℝ) / 32) * (1 + Real.log q / Real.log x) := by
  classical
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hlq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq1
  have htail := norm_sum_real_Ioc_le_of_dyadic_bound
    (fun p : ℕ => if p.Prime then (1 / (p : ℝ)) • χ (p : ZMod q) else 0)
    (fun a : ℝ => a ^ (-(1 : ℝ) / 32) * (1 + Real.log q / Real.log a))
    (K := 8 * C) (r := (2 : ℝ) ^ (-(1 : ℝ) / 32)) (by positivity)
    (Real.rpow_nonneg (by norm_num) _)
    (Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num))
    (by
      intro a ha
      have hla : 0 ≤ Real.log a := Real.log_nonneg (by linarith)
      have ha0 : 0 ≤ a := by linarith
      positivity)
    (fun a ha => reciprocal_character_profile_doubling hq1 ha)
    (by
      intro a b ha hab hb
      rw [← Finset.sum_filter]
      simpa only [mul_assoc] using
        reciprocal_prime_partial_dyadic_shell_bound χ hq hC hbound ha hab hb)
    hx hxy
  rw [← Finset.sum_filter] at htail
  simpa only [mul_assoc] using htail
end
section
open Finset Classical
end
section
open Finset Filter
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidatePWeight (c L q : ℝ) (p : ℕ) : ℝ :=
  (p : ℝ) * candidatePHarmonicTerm c L q p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateLocalizedWindowMass (c L eps q : ℝ) (r jStar J : ℕ) (hr : 0 < r) : ℝ :=
  ∑ p ∈ candidateSmallPSet c L (Real.exp ((c / 100) * L)),
    ∑ y : ∀ slot, candidatePrefixRestChoices c L eps r jStar J hr slot,
      (candidatePWeight c L q p / ((r.factorial : ℝ)^(candidateQIndices c L).card)) *
        ((primeProductWindow (candidateQBand (c * L) 0)
          ((p * orderedSlotProduct (candidatePrefixRestChoices c L eps r jStar J hr) y : ℕ) : ℝ)
          (Real.exp L)).card : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_P_weight_eq_marked (c L q : ℝ) {p : ℕ} (hp : p ≠ 0) :
    candidatePWeight c L q p =
      markedDivisorWeight (candidatePIndices c L) (candidatePBand (c * L)) q
        (fun j => ∑ a ∈ candidatePBand (c * L) j, 1 / (a : ℝ)) (fun _ => 1) (p : ℤ) := by
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  unfold candidatePWeight candidatePHarmonicTerm oneMarkedGroupTerm
  field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_P_weight_nonneg (c L : ℝ) {q : ℝ} (hq : 0 ≤ q) (p : ℕ) :
    0 ≤ candidatePWeight c L q p := by
  apply mul_nonneg (Nat.cast_nonneg p)
  apply div_nonneg
  · exact marked_divisor_weight_nonneg _ _ hq _ _
      (fun _ _ => sum_nonneg (fun _ _ => by positivity)) _
  · exact Nat.cast_nonneg p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_P_weight_harmonic (c L q : ℝ) {p : ℕ} (hp : p ≠ 0) :
    candidatePWeight c L q p / (p : ℝ) = candidatePHarmonicTerm c L q p := by
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  unfold candidatePWeight
  exact mul_div_cancel_left₀ _ hpR
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_small_P_weight_harmonic_sum (c L q X : ℝ) :
    (∑ p ∈ candidateSmallPSet c L X, candidatePWeight c L q p / (p : ℝ)) =
      candidateSmallPHarmonicMass c L q X := by
  rw [candidate_small_P_mass_eq_finite_sum]
  exact sum_congr rfl (fun _ hp => candidate_P_weight_harmonic c L q (candidate_small_P_set_nonzero hp))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_rest_free_prime_count {c eps : ℝ} {r J : ℕ}
    (hc : 0 < c) (hr : 0 < r) (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1/10)
    (hcenter : (11/5 : ℝ) * (r : ℝ) * c = 1)
    (hepsr : eps * (r : ℝ) ≤ 1/400) (hJ : 1000 * (r : ℝ) ≤ 2^J) :
    ∀ᶠ L : ℝ in atTop, ∀ jStar : ℕ, J < jStar →
      ∀ p ∈ candidateSmallPSet c L (Real.exp ((c / 100) * L)),
      ∀ y : ∀ slot, candidatePrefixRestChoices c L eps r jStar J hr slot,
      (Real.exp L /
        ((p * orderedSlotProduct (candidatePrefixRestChoices c L eps r jStar J hr) y : ℕ) : ℝ)) *
        ((((2 * Real.log 2 - 1) / 16) / ((6/5 : ℝ) * c)) / L) ≤
      ((primeProductWindow (candidateQBand (c * L) 0)
        ((p * orderedSlotProduct (candidatePrefixRestChoices c L eps r jStar J hr) y : ℕ) : ℝ)
        (Real.exp L)).card : ℝ) := by
  have hcc : c ≤ (6/5 : ℝ) * c := by linarith
  filter_upwards [eventually_candidate_rest_tuple_log_window hc hr heps0 heps1 hcenter hepsr hJ,
    eventually_primeProductWindow_card_lower hc hcc, eventually_ge_atTop (0 : ℝ)] with L hw hcCount hL
  intro jStar hJstar p hp y
  have hrest := candidate_rest_tuple_nonzero hr (mul_nonneg hc.le hL) heps1 hJstar y
  have hn0 : (0 : ℝ) < (p * orderedSlotProduct (candidatePrefixRestChoices c L eps r jStar J hr) y : ℕ) := by
    exact_mod_cast Nat.pos_of_ne_zero (mul_ne_zero (candidate_small_P_set_nonzero hp) hrest)
  have hwindow := hw jStar hJstar y p hp
  refine hcCount _ _ _ (fun _ ha => (mem_filter.mp ha).2) hn0 (Real.exp_pos L)
    (wide_prime_window_subset_candidateQBand hn0 (Real.exp_pos L) hwindow.1 hwindow.2) hwindow.1 ?_
  have hlog16 : 0 ≤ Real.log 16 := Real.log_nonneg (by norm_num)
  nlinarith [hwindow.2]
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_untilted_kernel_column_bound {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (C : G → Finset (Fin J))
    (hV : ∀ g, 0 < V g) (hMass : ∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g)
    (ζ : ℝ)
    (K : RepeatedBigLists P J ell → RepeatedBigLists P J ell → PhysicalAuxLabels P C → ℂ)
    (B : ℝ) (hB : 0 ≤ B) (hK : ∀ x y a, ‖K x y a‖ ≤ B)
    (target : RepeatedBigLists P J ell) :
    (∑ aux, ∑ source, repeatedBigActiveMass V (fun _ _ => 1) source *
      ‖repeatedBigKernel V (fun _ _ => 1) C ζ K aux source target‖) ≤
        B * repeatedBigActiveMass V (fun _ _ => 1) target := by
  calc
    _ = ∑ aux, ∑ source, repeatedBigActiveMass V (fun _ _ => 1) target *
        ‖repeatedBigKernel V (fun _ _ => 1) C ζ (fun x y a => K y x a) aux target source‖ := by
      apply sum_congr rfl
      intro aux ha
      apply sum_congr rfl
      intro source hs
      exact repeated_big_untilted_kernel_weighted_norm_reverse V (fun g => (hV g).le) C ζ K aux source target
    _ = repeatedBigActiveMass V (fun _ _ => 1) target *
        ∑ aux, ∑ source, ‖repeatedBigKernel V (fun _ _ => 1) C ζ
          (fun x y a => K y x a) aux target source‖ := by simp_rw [mul_sum]
    _ ≤ repeatedBigActiveMass V (fun _ _ => 1) target * B :=
      mul_le_mul_of_nonneg_left (repeated_big_untilted_kernel_row_bound V C hV hMass ζ
        (fun x y a => K y x a) B hB (fun x y a => hK y x a) target)
        (repeated_big_untilted_active_mass_nonneg V (fun g => (hV g).le) target)
    _ = _ := mul_comm _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_dominated_schur {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (C : G → Finset (Fin J))
    (hV : ∀ g, 0 < V g) (hMass : ∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g)
    (ζ : ℝ)
    (K : RepeatedBigLists P J ell → RepeatedBigLists P J ell → PhysicalAuxLabels P C → ℂ)
    (B : ℝ) (hB : 0 ≤ B) (hK : ∀ x y a, ‖K x y a‖ ≤ B)
    (E : RepeatedBigLists P J ell → RepeatedBigLists P J ell → ℂ)
    (η : ℝ) (hη : 0 ≤ η)
    (hE : ∀ source target, ‖E source target‖ ≤ η *
      ∑ aux, ‖repeatedBigKernel V (fun _ _ => 1) C ζ K aux source target‖)
    (f : RepeatedBigLists P J ell → ℂ) :
    cleanActiveNorm (repeatedBigActiveMass V (fun _ _ => 1))
        (fun source => ∑ target, E source target * f target) ≤
      (η * B) * cleanActiveNorm (repeatedBigActiveMass V (fun _ _ => 1)) f := by
  have hμ := repeated_big_untilted_active_mass_nonneg (P := P) (J := J) (ell := ell) V (fun g => (hV g).le)
  have hrow (source : RepeatedBigLists P J ell) :
      ∑ target, ‖E source target‖ ≤ η * B := by
    calc
      _ ≤ ∑ target, η * ∑ aux, ‖repeatedBigKernel V (fun _ _ => 1) C ζ K aux source target‖ :=
        sum_le_sum (fun target _ => hE source target)
      _ = η * ∑ aux, ∑ target, ‖repeatedBigKernel V (fun _ _ => 1) C ζ K aux source target‖ := by
        rw [← mul_sum, sum_comm]
      _ ≤ η * B := mul_le_mul_of_nonneg_left
        (repeated_big_untilted_kernel_row_bound V C hV hMass ζ K B hB hK source) hη
  have hcol (target : RepeatedBigLists P J ell) :
      ∑ source, repeatedBigActiveMass V (fun _ _ => 1) source * ‖E source target‖ ≤
        (η * B) * repeatedBigActiveMass V (fun _ _ => 1) target := by
    calc
      _ ≤ ∑ source, repeatedBigActiveMass V (fun _ _ => 1) source *
          (η * ∑ aux, ‖repeatedBigKernel V (fun _ _ => 1) C ζ K aux source target‖) :=
        sum_le_sum (fun source _ => mul_le_mul_of_nonneg_left (hE source target) (hμ source))
      _ = η * ∑ aux, ∑ source, repeatedBigActiveMass V (fun _ _ => 1) source *
          ‖repeatedBigKernel V (fun _ _ => 1) C ζ K aux source target‖ := by
        simp_rw [mul_sum]
        rw [sum_comm]
        apply sum_congr rfl
        intro aux ha
        apply sum_congr rfl
        intro source hs
        ring
      _ ≤ η * (B * repeatedBigActiveMass V (fun _ _ => 1) target) :=
        mul_le_mul_of_nonneg_left
          (repeated_big_untilted_kernel_column_bound V C hV hMass ζ K B hB hK target) hη
      _ = _ := by ring
  have h := finite_weighted_schur_transition_norm univ
    (repeatedBigActiveMass V (fun _ _ => 1)) (fun _ => 1) E
    (fun source _ => hμ source) (fun _ _ => zero_lt_one)
    (mul_nonneg hη hB) (mul_nonneg hη hB)
    (fun source _ => by simpa only [mul_one] using hrow source)
    (fun target _ => by simpa only [mul_one] using hcol target) f
  simpa only [cleanActiveNorm, ← pow_two, Real.sqrt_sq (mul_nonneg hη hB)] using h
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem reciprocal_prime_interval_bound_of_zero_free
    (hZ : PrimitiveZeroFreeHalfPlane) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ), 0 < q →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
        ∀ x y : ℝ, 2 ≤ x → x ≤ y →
          ‖∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime,
            (1 / (p : ℝ)) • χ (p : ZMod q)‖ ≤
            C * x ^ (-(1 : ℝ) / 32) * (1 + Real.log q / Real.log x) := by
  classical
  obtain ⟨A, hA, htheta⟩ := primitive_twistedTheta_power_saving_linear_log hZ
  let D := 8 * A / (1 - (2 : ℝ) ^ (-(1 : ℝ) / 32))
  have hr : (2 : ℝ) ^ (-(1 : ℝ) / 32) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg (by norm_num) (by norm_num)
  have hD : 0 < D := by dsimp [D]; positivity
  refine ⟨D + 4, by positivity, ?_⟩
  intro q hq χ hχ x y hx hxy
  let : NeZero q := ⟨hq.ne'⟩
  have hd : 0 < χ.conductor := Nat.pos_of_ne_zero χ.conductor_ne_zero
  have hdq : χ.conductor ≤ q := Nat.le_of_dvd hq χ.conductor_dvd_level
  have hprimitive : χ.primitiveCharacter ≠ 1 := by
    intro he
    apply hχ
    rw [← χ.changeLevel_primitiveCharacter, he, map_one]
  let ψ : OAI.Ostmann.PrimitiveComplexCharacter :=
    ⟨χ.conductor, hd, χ.primitiveCharacter, χ.primitiveCharacter_isPrimitive, hprimitive⟩
  have hp := reciprocal_prime_interval_bound_of_theta χ.primitiveCharacter hd hA.le
    (fun z hz => htheta ψ z hz) hx hxy
  have hx0 : 0 < x := by linarith
  have hlx : 0 < Real.log x := Real.log_pos (by linarith)
  have hd0 : (0 : ℝ) < χ.conductor := by exact_mod_cast hd
  have hlogs : Real.log (χ.conductor : ℝ) ≤ Real.log (q : ℝ) :=
    Real.log_le_log hd0 (by exact_mod_cast hdq)
  have hp' : ‖∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime,
        (1 / (p : ℝ)) • χ.primitiveCharacter (p : ZMod χ.conductor)‖ ≤
      D * x ^ (-(1 : ℝ) / 32) * (1 + Real.log q / Real.log x) := by
    apply hp.trans
    change D * x ^ (-(1 : ℝ) / 32) * (1 + Real.log χ.conductor / Real.log x) ≤ _
    gcongr
  have he := norm_reciprocal_prime_sum_sub_primitive_le_decay hq χ
    ((Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime)
    (fun p hp => (Finset.mem_filter.mp hp).2) hx (fun p hp => by
      have hm := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1
      exact ((Nat.floor_lt hx0.le).mp hm).le)
  calc
    _ = ‖((∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime,
          (1 / (p : ℝ)) • χ (p : ZMod q)) -
        (∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime,
          (1 / (p : ℝ)) • χ.primitiveCharacter (p : ZMod χ.conductor))) +
        (∑ p ∈ (Finset.Ioc ⌊x⌋₊ ⌊y⌋₊).filter Nat.Prime,
          (1 / (p : ℝ)) • χ.primitiveCharacter (p : ZMod χ.conductor))‖ := by
      rw [sub_add_cancel]
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add he hp')
    _ = _ := by ring
end
section
open Finset Filter
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_localized_mass_harmonic_lower {c eps q : ℝ} {r J : ℕ}
    (hc : 0 < c) (hr : 0 < r) (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1/10) (hq : 0 ≤ q)
    (hcenter : (11/5 : ℝ) * (r : ℝ) * c = 1)
    (hepsr : eps * (r : ℝ) ≤ 1/400) (hJ : 1000 * (r : ℝ) ≤ 2^J) :
    ∀ᶠ L : ℝ in atTop, ∀ jStar : ℕ, J < jStar →
      Real.exp L * ((((2 * Real.log 2 - 1) / 16) / ((6/5 : ℝ) * c)) / L) *
        candidateSmallPHarmonicMass c L q (Real.exp ((c / 100) * L)) *
        candidatePrefixRestHarmonicMass c L eps r jStar J hr ≤
      candidateLocalizedWindowMass c L eps q r jStar J hr := by
  filter_upwards [eventually_candidate_rest_free_prime_count hc hr heps0 heps1 hcenter hepsr hJ]
    with L hcount
  intro jStar hJstar
  have h := indexed_free_prime_mass_lower
    (candidateSmallPSet c L (Real.exp ((c / 100) * L))) (candidateQBand (c * L) 0)
    (candidatePWeight c L q)
    (orderedSlotProduct (candidatePrefixRestChoices c L eps r jStar J hr))
    ((r.factorial : ℝ)^(candidateQIndices c L).card) (Real.exp L)
    ((((2 * Real.log 2 - 1) / 16) / ((6/5 : ℝ) * c)) / L)
    (by positivity) (fun p _ => candidate_P_weight_nonneg c L hq p) (hcount jStar hJstar)
  rw [candidate_small_P_weight_harmonic_sum, ← candidate_prefix_rest_mass_eq_tuple_sum] at h
  exact h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_localized_window_mass_lower {c q : ℝ} {r : ℕ}
    (hc : 0 < c) (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcenter : (11/5 : ℝ) * (r : ℝ) * c = 1) :
    ∃ eps : ℝ, ∃ J : ℕ, ∃ K : ℝ, 0 < eps ∧ eps ≤ 1/10 ∧ 0 < K ∧
      ∀ᶠ L : ℝ in atTop, ∀ jStar : ℕ, J < jStar →
        K * (Real.exp L / L) * candidateOneMarkedHarmonicMass c L q *
          candidateQHarmonicMass c L r jStar ≤
        candidateLocalizedWindowMass c L eps q r jStar J hr := by
  obtain ⟨eps, J, heps, heps1, hepsr, hJ⟩ := exists_candidate_localization_parameters hr
  obtain ⟨rho, hrho, hrest⟩ := exists_candidate_prefix_rest_mass_fraction hc heps heps1 r J hr
  let D : ℝ := ((2 * Real.log 2 - 1) / 16) / ((6/5 : ℝ) * c)
  have hD : 0 < D := div_pos wide_prime_window_lower_constant_pos (by positivity)
  refine ⟨eps, J, D * rho / 2, heps, heps1, by positivity, ?_⟩
  filter_upwards [eventually_candidate_localized_mass_harmonic_lower hc hr heps.le heps1 hq0
      hcenter hepsr hJ, hrest,
    eventually_candidate_small_P_half_mass hc hq0 hq1 (by positivity : 0 < c / 100),
    eventually_gt_atTop (0 : ℝ)] with L hmass hrmass hsmall hL
  intro jStar hJstar
  have hQ0 : 0 ≤ candidateQHarmonicMass c L r jStar := by
    apply tsum_nonneg
    intro n
    exact div_nonneg (candidate_Q_weight_nonneg c L r jStar n) (Nat.cast_nonneg n)
  have hparts : (candidateOneMarkedHarmonicMass c L q / 2) *
        (rho * candidateQHarmonicMass c L r jStar) ≤
      candidateSmallPHarmonicMass c L q (Real.exp ((c / 100) * L)) *
        candidatePrefixRestHarmonicMass c L eps r jStar J hr :=
    mul_le_mul hsmall (hrmass jStar hJstar) (mul_nonneg hrho.le hQ0)
      (candidate_small_P_harmonic_nonneg c L q _ hq0)
  calc
    _ = (Real.exp L * (D / L)) *
        ((candidateOneMarkedHarmonicMass c L q / 2) *
          (rho * candidateQHarmonicMass c L r jStar)) := by ring
    _ ≤ (Real.exp L * (D / L)) *
        (candidateSmallPHarmonicMass c L q (Real.exp ((c / 100) * L)) *
          candidatePrefixRestHarmonicMass c L eps r jStar J hr) :=
      mul_le_mul_of_nonneg_left hparts (by positivity)
    _ = Real.exp L * (D / L) *
        candidateSmallPHarmonicMass c L q (Real.exp ((c / 100) * L)) *
          candidatePrefixRestHarmonicMass c L eps r jStar J hr := by ring
    _ ≤ _ := hmass jStar hJstar
end
section
open Finset
open scoped Classical
end
section
open Finset Filter
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateRestrictedOrdinaryMass (c L eps q : ℝ) (r jStar J : ℕ) : ℝ :=
  ∑ p ∈ candidateSmallPSet c L (Real.exp ((c / 100) * L)),
    candidatePWeight c L q p *
      ∑ n ∈ arithmeticProductWindow p (Real.exp L),
        orderedSlotWeight (candidatePrefixChoices c L eps r jStar J)
          ((r.factorial : ℝ)^(candidateQIndices c L).card) n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateOrdinaryWindowMass (c L q : ℝ) (r jStar : ℕ) : ℝ :=
  ∑ p ∈ candidateSmallPSet c L (Real.exp ((c / 100) * L)),
    candidatePWeight c L q p *
      ∑ n ∈ arithmeticProductWindow p (Real.exp L), candidateQWeight c L r jStar n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_restricted_ordinary_eq_localized (c L eps q : ℝ) (r jStar J : ℕ)
    (hr : 0 < r) (hJ : J < jStar) :
    candidateRestrictedOrdinaryMass c L eps q r jStar J =
      candidateLocalizedWindowMass c L eps q r jStar J hr := by
  classical
  unfold candidateRestrictedOrdinaryMass candidateLocalizedWindowMass
  apply sum_congr rfl
  intro p hp
  rw [ordered_slot_arithmetic_window_split _ (candidateFreeSlot c L r hr) _
      (candidate_small_P_set_nonzero hp), candidate_prefix_free_choice c L eps r jStar J hr hJ,
    mul_sum]
  apply sum_congr rfl
  intro y _
  change candidatePWeight c L q p *
    (((primeProductWindow (candidateQBand (c * L) 0)
      ((p * orderedSlotProduct (candidatePrefixRestChoices c L eps r jStar J hr) y : ℕ) : ℝ)
      (Real.exp L)).card : ℝ) / ((r.factorial : ℝ)^(candidateQIndices c L).card)) = _
  ring
end
section
open Finset Filter
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_restricted_ordinary_mass_le {c L eps q : ℝ} {r jStar J : ℕ}
    (hcL : 0 ≤ c * L) (heps : eps ≤ 1/10) (hq : 0 ≤ q) (hJ : J < jStar) :
    candidateRestrictedOrdinaryMass c L eps q r jStar J ≤
      candidateOrdinaryWindowMass c L q r jStar := by
  apply sum_le_sum
  intro p _
  apply mul_le_mul_of_nonneg_left _ (candidate_P_weight_nonneg c L hq p)
  apply sum_le_sum
  intro n _
  exact ordered_slot_weight_mono _ _ (candidatePrefixChoices_subset hcL heps hJ) (by positivity) n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_localized_mass_le_ordinary {c L eps q : ℝ} {r jStar J : ℕ}
    (hr : 0 < r) (hcL : 0 ≤ c * L) (heps : eps ≤ 1/10) (hq : 0 ≤ q) (hJ : J < jStar) :
    candidateLocalizedWindowMass c L eps q r jStar J hr ≤
      candidateOrdinaryWindowMass c L q r jStar := by
  rw [← candidate_restricted_ordinary_eq_localized c L eps q r jStar J hr hJ]
  exact candidate_restricted_ordinary_mass_le hcL heps hq hJ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_ordinary_window_mass_lower {c q : ℝ} {r : ℕ}
    (hc : 0 < c) (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcenter : (11/5 : ℝ) * (r : ℝ) * c = 1) :
    ∃ K : ℝ, 0 < K ∧ ∃ J : ℕ,
      ∀ᶠ L : ℝ in atTop, ∀ jStar : ℕ, J < jStar →
        K * (Real.exp L / L) * candidateOneMarkedHarmonicMass c L q *
          candidateQHarmonicMass c L r jStar ≤
        candidateOrdinaryWindowMass c L q r jStar := by
  obtain ⟨eps, J, K, _, heps1, hK, hmass⟩ :=
    exists_candidate_localized_window_mass_lower hc hr hq0 hq1 hcenter
  refine ⟨K, hK, J, ?_⟩
  filter_upwards [hmass, eventually_ge_atTop (0 : ℝ)] with L hL hL0
  intro jStar hJ
  exact (hL jStar hJ).trans (candidate_localized_mass_le_ordinary hr
    (mul_nonneg hc.le hL0) heps1 hq0 hJ)
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ghostPhaseBorn {R : Type*} (z : GhostPhaseState R) : Prop := z ≠ some none
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostPhaseBornSupport {P : Type*} [Fintype P] {R : P → Type*}
    (z : (p : P) → GhostPhaseState (R p)) : Finset P := by
  classical
  exact univ.filter (fun p => ghostPhaseBorn (z p))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_mem_born_support {P : Type*} [Fintype P] {R : P → Type*}
    (z : (p : P) → GhostPhaseState (R p)) (p : P) :
    p ∈ ghostPhaseBornSupport z ↔ z p ≠ some none := by
  classical
  unfold ghostPhaseBornSupport
  exact mem_filter.trans (and_iff_right (mem_univ p))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_pending_subset_born {P : Type*} [Fintype P] {R : P → Type*}
    (z : (p : P) → GhostPhaseState (R p)) :
    ghostPhasePendingSupport z ⊆ ghostPhaseBornSupport z := by
  classical
  intro p hp
  obtain ⟨r, hr⟩ : ∃ r, z p = some (some (some r)) := by
    simpa only [ghostPhasePendingSupport, mem_filter, mem_univ, true_and] using hp
  rw [ghost_phase_mem_born_support, hr]
  simp
end
section
open Finset
open scoped Classical
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def finiteRowComposition {S : Nat → Type*} {V : Type*}
    (row : (i : Nat) → (S (i + 1) → V) → S i → V) :
    (n : Nat) → (S n → V) → S 0 → V
  | 0, F => F
  | n + 1, F => finiteRowComposition row n (row n F)
section
variable
  {S : Nat → Type*}
  {V : Type*}
  (row : (i : Nat) → (S (i + 1) → V) → S i → V)
include S V row
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_row_composition_zero  (F : S 0 → V) :
    finiteRowComposition row 0 F = F := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_row_composition_succ
    (n : Nat) (F : S (n + 1) → V) :
    finiteRowComposition row (n + 1) F = finiteRowComposition row n (row n F) := rfl
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_row_composition_intertwines {S T : Nat → Type*} {V : Type*}
    (rowS : (i : Nat) → (S (i + 1) → V) → S i → V)
    (rowT : (i : Nat) → (T (i + 1) → V) → T i → V)
    (readout : (i : Nat) → S i → T i)
    (hrow : ∀ i (F : T (i + 1) → V),
      rowS i (F ∘ readout (i + 1)) = (rowT i F) ∘ readout i)
    (n : Nat) (F : T n → V) :
    finiteRowComposition rowS n (F ∘ readout n) =
      (finiteRowComposition rowT n F) ∘ readout 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [finite_row_composition_succ, hrow n F, finite_row_composition_succ]
      exact ih (rowT n F)
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostPhaseStateActiveSupport {P : Type*} [Fintype P]
    {R : P → Type*} (z : (p : P) → GhostPhaseState (R p)) : Finset P := by
  classical
  exact univ.filter (fun p => z p = none)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_mem_state_active_support {P : Type*} [Fintype P]
    {R : P → Type*} (z : (p : P) → GhostPhaseState (R p)) (p : P) :
    p ∈ ghostPhaseStateActiveSupport z ↔ z p = none := by
  classical
  unfold ghostPhaseStateActiveSupport
  exact mem_filter.trans (and_iff_right (mem_univ p))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_state_active_subset_born {P : Type*} [Fintype P]
    {R : P → Type*} (z : (p : P) → GhostPhaseState (R p)) :
    ghostPhaseStateActiveSupport z ⊆ ghostPhaseBornSupport z := by
  intro p hp
  rw [ghost_phase_mem_state_active_support] at hp
  rw [ghost_phase_mem_born_support, hp]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_state_active_support_of_mask {P : Type*} [Fintype P]
    {R : P → Type*} (a : P → Bool) (z : (p : P) → GhostPhaseState (R p))
    (hz : ghostPhaseMask a z) :
    ghostPhaseStateActiveSupport z = ghostPhaseActivitySupport a := by
  classical
  ext p
  rw [ghost_phase_mem_state_active_support]
  simp only [ghostPhaseActivitySupport, mem_filter, mem_univ, true_and]
  have hp := hz p
  cases ha : a p <;> cases he : z p <;> simp_all
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def globalBirthMemoryBase {P : Type*} {R : P → Type*}
    (active born : Finset P) : (p : P) → GhostPhaseState (R p) := by
  classical
  exact fun p => if p ∈ active then none else
    if p ∈ born then some (some none) else some none
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def globalBirthMemoryReadout {P : Type*} {R : P → Type*}
    (active born : Finset P) (q : FiniteOrderedTuple (Σ p, R p)) :
    (p : P) → GhostPhaseState (R p) :=
  ghostPhaseMemoryReadout (globalBirthMemoryBase active born) q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_memory_base_eq_outside_pending {P : Type*} [Fintype P]
    {R : P → Type*} (z : (p : P) → GhostPhaseState (R p)) (p : P)
    (hp : p ∉ ghostPhasePendingSupport z) :
    globalBirthMemoryBase (ghostPhaseStateActiveSupport z) (ghostPhaseBornSupport z) p =
      z p := by
  classical
  have hn : ¬ ∃ r, z p = some (some (some r)) := by
    simpa only [ghostPhasePendingSupport, mem_filter, mem_univ, true_and] using hp
  cases he : z p with
  | none => simp [globalBirthMemoryBase, ghost_phase_mem_state_active_support, he]
  | some c =>
      cases c with
      | none => simp [globalBirthMemoryBase, ghost_phase_mem_state_active_support,
          ghost_phase_mem_born_support, he]
      | some c =>
          cases c with
          | none => simp [globalBirthMemoryBase, ghost_phase_mem_state_active_support,
              ghost_phase_mem_born_support, he]
          | some r => exact (hn ⟨r, he⟩).elim
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_memory_readout_eq {P : Type*} [Fintype P] [DecidableEq P]
    {R : P → Type*} (z : (p : P) → GhostPhaseState (R p))
    (q : FiniteOrderedTuple (Σ p, R p))
    (hsupport : univ.image (fun j => (q.2 j).1) = ghostPhasePendingSupport z)
    (hparticle : ∀ j, z (q.2 j).1 = some (some (some (q.2 j).2))) :
    globalBirthMemoryReadout (ghostPhaseStateActiveSupport z) (ghostPhaseBornSupport z) q =
      z := by
  exact ghost_phase_memory_readout_eq _ z q hsupport hparticle
    (global_birth_memory_base_eq_outside_pending z)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_memory_readout_eq_of_mask {P : Type*} [Fintype P] [DecidableEq P]
    {R : P → Type*} (a : P → Bool) (z : (p : P) → GhostPhaseState (R p))
    (hz : ghostPhaseMask a z) (q : FiniteOrderedTuple (Σ p, R p))
    (hsupport : univ.image (fun j => (q.2 j).1) = ghostPhasePendingSupport z)
    (hparticle : ∀ j, z (q.2 j).1 = some (some (some (q.2 j).2))) :
    globalBirthMemoryReadout (ghostPhaseActivitySupport a) (ghostPhaseBornSupport z) q =
      z := by
  rw [← ghost_phase_state_active_support_of_mask a z hz]
  exact global_birth_memory_readout_eq z q hsupport hparticle
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostPhaseFiniteTensorTraceWeight {P : Type*} [Fintype P]
    {R : P → Type*} [∀ p, Fintype (R p)] [∀ p, DecidableEq (R p)]
    (isVisit : ℕ → Bool) (atgt asrc : ℕ → P → Bool)
    (htgt hsrc : ℕ → (p : P) → R p) (η β : ℕ → P → ℝ)
    (a0 : P → Bool) (β0 : P → ℝ) (an : P → Bool) {n : ℕ}
    (x : Fin (n + 1) → (p : P) → GhostPhaseState (R p)) : ℝ :=
  ∏ p, ghostPhaseFiniteTraceWeight isVisit (fun j => atgt j p) (fun j => asrc j p)
    (fun j => htgt j p) (fun j => hsrc j p) (fun j => η j p) (fun j => β j p)
    (a0 p) (β0 p) (an p) (fun j => x j p)
section TensorTrace
variable {P : Type*} [Fintype P] {R : P → Type*}
  [∀ p, Fintype (R p)] [∀ p, DecidableEq (R p)]
  (isVisit : ℕ → Bool) (atgt asrc : ℕ → P → Bool)
  (htgt hsrc : ℕ → (p : P) → R p) (η β : ℕ → P → ℝ)
  (a0 : P → Bool) (β0 : P → ℝ) (an : P → Bool) {n : ℕ}
  (x : Fin (n + 1) → (p : P) → GhostPhaseState (R p))
  (hx : ghostPhaseFiniteTensorTraceWeight isVisit atgt asrc htgt hsrc η β a0 β0 an x ≠ 0)
include hx
end TensorTrace
end
section
open Finset
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def GlobalBirthEdgeEventValid {S J P : Type*} [DecidableEq S] [DecidableEq P]
    (H : Finset P) (f : J ↪ P) (target : S ↪ P)
    {eligible : Finset J} (event : FixedTargetEdgeEvent S J P eligible) : Prop :=
  unrestrictedTargetLabels event.1 (fun s => f (event.2.1 s).val) event.2.2 = target ∧
    ∀ s, event.2.2 s ∉ H
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_event_implies_fixed_target {S J P : Type*} [Fintype J]
    [DecidableEq S] [DecidableEq P] (H : Finset P) (f : J ↪ P) (target : S ↪ P)
    (hH : univ.image f ⊆ H) {eligible : Finset J}
    (event : FixedTargetEdgeEvent S J P eligible)
    (h : GlobalBirthEdgeEventValid H f target event) :
    FixedTargetEdgeEventValid f target event :=
  ⟨h.1, fun s hs => h.2 s (hH hs)⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fixed_target_fresh_outside_born {P : Type*} [Fintype P] [DecidableEq P]
    {R : P → Type*} [∀ p, AddGroup (R p)] [∀ p, DecidableEq (R p)] {N t : ℕ}
    (atgt asrc : P → Bool) (delta : (p : P) → R p)
    (w : (p : P) → GhostPhaseState (R p)) (hw : ghostPhaseMask asrc w)
    (f : DistinctOrderedSupport (Fin N) (ghostPhasePendingSupport w))
    (target : Fin t ↪ P) (htarget : univ.image target = ghostPhaseNewRunSet atgt asrc)
    (hc : ∀ p, ghostPhaseMovingEdgeCompatible (atgt p) (asrc p) (delta p) (w p) = true)
    {eligible : Finset (Fin N)} (event : FixedTargetEdgeEvent (Fin t) (Fin N) P eligible)
    (h : FixedTargetEdgeEventValid f.val target event) :
    ∀ s, event.2.2 s ∉ ghostPhaseBornSupport w := by
  intro s
  have hp : event.2.2 s ∈ ghostPhaseFreshSet atgt asrc w := by
    rw [← ghost_phase_new_run_without_pending atgt asrc delta w hw hc,
      ← htarget, ← distinct_ordered_support_image f]
    refine mem_sdiff.mpr ⟨?_, h.2 s⟩
    refine mem_image.mpr ⟨s.val, mem_univ _, ?_⟩
    exact (congrFun (fixed_target_edge_event_fresh f.val target event h) s).symm
  have hu : w (event.2.2 s) = some none := by
    simp only [ghostPhaseFreshSet, mem_filter, mem_univ, true_and,
      ghostPhaseEdgeFresh, Bool.and_eq_true, decide_eq_true_eq] at hp
    exact hp.2
  rw [ghost_phase_mem_born_support, hu]
  exact not_not_intro rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_event_valid_iff_fixed_target {P : Type*} [Fintype P] [DecidableEq P]
    {R : P → Type*} [∀ p, AddGroup (R p)] [∀ p, DecidableEq (R p)] {N t : ℕ}
    (atgt asrc : P → Bool) (delta : (p : P) → R p)
    (w : (p : P) → GhostPhaseState (R p)) (hw : ghostPhaseMask asrc w)
    (f : DistinctOrderedSupport (Fin N) (ghostPhasePendingSupport w))
    (target : Fin t ↪ P) (htarget : univ.image target = ghostPhaseNewRunSet atgt asrc)
    (hc : ∀ p, ghostPhaseMovingEdgeCompatible (atgt p) (asrc p) (delta p) (w p) = true)
    {eligible : Finset (Fin N)} (event : FixedTargetEdgeEvent (Fin t) (Fin N) P eligible) :
    GlobalBirthEdgeEventValid (ghostPhaseBornSupport w) f.val target event ↔
      FixedTargetEdgeEventValid f.val target event := by
  constructor
  · apply global_birth_event_implies_fixed_target
    rw [distinct_ordered_support_image f]
    exact ghost_phase_pending_subset_born w
  · intro h
    exact ⟨h.1, fixed_target_fresh_outside_born atgt asrc delta w hw f target htarget hc event h⟩
end
section
open Finset
section
variable
  {R : Type*}
  [sharedInstance1 : AddGroup R]
  (atgt asrc store : Bool)
  (delta : R)
  (w : GhostPhaseState R)
  (hw : w.isSome = !asrc)
  (hs : store = true → atgt = false ∧ asrc = true)
include R sharedInstance1 atgt asrc store delta w hw hs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_selected_moving_isSome  :
    (ghostPhaseMovingChoiceTarget atgt asrc delta store w).isSome = !atgt := by
  cases atgt <;> cases asrc <;> cases store <;>
    rcases w with _ | (_ | (_ | r)) <;>
    simp_all [ghostPhaseMovingChoiceTarget, ghostPhaseEdgeBaseTarget,
      ghostPhaseEdgeStoreTarget, ghostPhaseShift_unborn,
      ghostPhaseShift_completed, ghostPhaseShift_pending]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_selected_moving_born_iff  :
    ghostPhaseBorn (ghostPhaseMovingChoiceTarget atgt asrc delta store w) ↔
      ghostPhaseBorn w ∨ atgt = true := by
  cases atgt <;> cases asrc <;> cases store <;>
    rcases w with _ | (_ | (_ | r)) <;>
    simp_all [ghostPhaseBorn, ghostPhaseMovingChoiceTarget, ghostPhaseEdgeBaseTarget,
      ghostPhaseEdgeStoreTarget, ghostPhaseShift_unborn,
      ghostPhaseShift_completed, ghostPhaseShift_pending]
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_selected_moving_mask {P : Type*} {R : P → Type*}
    [∀ p, AddGroup (R p)] (atgt asrc store : P → Bool) (delta : (p : P) → R p)
    (w : (p : P) → GhostPhaseState (R p)) (hw : ghostPhaseMask asrc w)
    (hs : ∀ p, store p = true → atgt p = false ∧ asrc p = true) :
    ghostPhaseMask atgt
      (fun p => ghostPhaseMovingChoiceTarget (atgt p) (asrc p) (delta p) (store p) (w p)) :=
  fun p => ghost_phase_selected_moving_isSome (atgt p) (asrc p) (store p)
    (delta p) (w p) (hw p) (hs p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_selected_moving_active_support {P : Type*} [Fintype P]
    {R : P → Type*} [∀ p, AddGroup (R p)]
    (atgt asrc store : P → Bool) (delta : (p : P) → R p)
    (w : (p : P) → GhostPhaseState (R p)) (hw : ghostPhaseMask asrc w)
    (hs : ∀ p, store p = true → atgt p = false ∧ asrc p = true) :
    ghostPhaseStateActiveSupport
      (fun p => ghostPhaseMovingChoiceTarget (atgt p) (asrc p) (delta p) (store p) (w p)) =
      ghostPhaseActivitySupport atgt :=
  ghost_phase_state_active_support_of_mask atgt _
    (ghost_phase_selected_moving_mask atgt asrc store delta w hw hs)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_selected_moving_born_support {P : Type*} [Fintype P] [DecidableEq P]
    {R : P → Type*} [∀ p, AddGroup (R p)]
    (atgt asrc store : P → Bool) (delta : (p : P) → R p)
    (w : (p : P) → GhostPhaseState (R p)) (hw : ghostPhaseMask asrc w)
    (hs : ∀ p, store p = true → atgt p = false ∧ asrc p = true) :
    ghostPhaseBornSupport
      (fun p => ghostPhaseMovingChoiceTarget (atgt p) (asrc p) (delta p) (store p) (w p)) =
      ghostPhaseBornSupport w ∪ ghostPhaseActivitySupport atgt := by
  classical
  ext p
  rw [mem_union, ghost_phase_mem_born_support, ghost_phase_mem_born_support]
  change ghostPhaseBorn _ ↔ ghostPhaseBorn (w p) ∨ _
  simpa only [ghostPhaseActivitySupport, mem_filter, mem_univ, true_and] using
    ghost_phase_selected_moving_born_iff (atgt p) (asrc p) (store p)
      (delta p) (w p) (hw p) (hs p)
section ActualOutput
variable {P : Type*} [Fintype P] [DecidableEq P]
  {R : P → Type*} [∀ p, AddGroup (R p)] {t N : ℕ}
  (source : Fin t ↪ P) (stores promotions : Finset (Fin t))
  (atgt asrc : P → Bool) (delta : (p : P) → R p)
  (w : (p : P) → GhostPhaseState (R p)) (hw : ghostPhaseMask asrc w)
  (hsource : ∀ j, asrc (source j) = true)
  (hstores : ∀ j ∈ stores, atgt (source j) = false)
  (f : DistinctOrderedSupport (Fin N) (ghostPhasePendingSupport w))
  (old : (j : Fin N) → R (f.val j))
  {eligible : Finset (Fin N)} (e : promotions ↪ ↥eligible)
  (he : ∀ j, j ∈ promotionSelectedIndices e ↔ atgt (f.val j) = true)
include hw hsource hstores he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_selected_edge_readout
    (hold : ∀ j, w (f.val j) = some (some (some (old j)))) :
    globalBirthMemoryReadout (ghostPhaseActivitySupport atgt)
      (ghostPhaseBornSupport w ∪ ghostPhaseActivitySupport atgt)
      (unrestrictedEdgeOutput source (fun j => (⟨f.val j, old j⟩ : Σ p, R p))
        (fun p => ⟨p, 0⟩) (unrestrictedPhaseTransport delta) stores promotions e) =
      fun p => ghostPhaseMovingChoiceTarget (atgt p) (asrc p) (delta p)
        (distinctUnrestrictedStorageChoice source stores p) (w p) := by
  have hs := distinct_unrestricted_storage_allowed source stores atgt asrc hsource hstores
  rw [← ghost_phase_selected_moving_born_support atgt asrc
    (distinctUnrestrictedStorageChoice source stores) delta w hw hs]
  apply global_birth_memory_readout_eq_of_mask
  · exact ghost_phase_selected_moving_mask atgt asrc
      (distinctUnrestrictedStorageChoice source stores) delta w hw hs
  · exact distinct_unrestricted_output_support source stores promotions atgt asrc delta
      w hw hsource hstores f old e he
  · exact distinct_unrestricted_output_particle source stores promotions atgt asrc delta
      w hw hsource hstores f old e he hold
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_selected_edge_symmetric_readout
    (hold : ∀ j, w (f.val j) = some (some (some (old j))))
    (F : ((p : P) → GhostPhaseState (R p)) → ℂ) :
    symmetricPhaseReadout
      (globalBirthMemoryBase (ghostPhaseActivitySupport atgt)
        (ghostPhaseBornSupport w ∪ ghostPhaseActivitySupport atgt)) F
      (unrestrictedEdgeOutput source (fun j => (⟨f.val j, old j⟩ : Σ p, R p))
        (fun p => ⟨p, 0⟩) (unrestrictedPhaseTransport delta) stores promotions e) =
      F (fun p => ghostPhaseMovingChoiceTarget (atgt p) (asrc p) (delta p)
        (distinctUnrestrictedStorageChoice source stores p) (w p)) := by
  apply symmetric_phase_readout_eq_of_reconstruction
  · exact distinct_unrestricted_output_label_injective source stores promotions atgt asrc
      delta w hw hsource hstores f old e
  · exact distinct_unrestricted_output_support source stores promotions atgt asrc delta
      w hw hsource hstores f old e he
  · exact global_birth_selected_edge_readout source stores promotions atgt asrc delta
      w hw hsource hstores f old e he hold
end ActualOutput
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure GlobalBirthMemoryCoherent {P : Type*} [DecidableEq P]
    {R : P → Type*} (active born : Finset P)
    (q : FiniteOrderedTuple (Σ p, R p)) : Prop where
  label_injective : Function.Injective (Sigma.fst ∘ q.2)
  labels_born : univ.image (fun j => (q.2 j).1) ⊆ born
  labels_inactive : Disjoint (univ.image (fun j => (q.2 j).1)) active
  active_born : active ⊆ born
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_memory_readout_off_labels {P : Type*} [DecidableEq P]
    {R : P → Type*} (active born : Finset P)
    (q : FiniteOrderedTuple (Σ p, R p)) (p : P)
    (hp : p ∉ univ.image (fun j => (q.2 j).1)) :
    globalBirthMemoryReadout active born q p = globalBirthMemoryBase active born p := by
  classical
  have hn : ¬ ∃ j, (q.2 j).1 = p := by
    simpa only [mem_image, mem_univ, true_and] using hp
  simp only [globalBirthMemoryReadout, ghostPhaseMemoryReadout, dif_neg hn]
section
variable
  {P : Type*}
  {R : P → Type*}
  (active born : Finset P)
  (p : P)
include P R active born p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_memory_base_active_iff  :
    @globalBirthMemoryBase P R active born p = none ↔ p ∈ active := by
  classical
  by_cases ha : p ∈ active <;> by_cases hb : p ∈ born <;>
    simp [globalBirthMemoryBase, ha, hb]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_memory_base_not_pending  :
    ¬ ∃ r, @globalBirthMemoryBase P R active born p = some (some (some r)) := by
  classical
  by_cases ha : p ∈ active <;> by_cases hb : p ∈ born <;>
    simp [globalBirthMemoryBase, ha, hb]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_memory_base_born_iff  :
    ghostPhaseBorn (@globalBirthMemoryBase P R active born p) ↔ p ∈ active ∨ p ∈ born := by
  classical
  by_cases ha : p ∈ active <;> by_cases hb : p ∈ born <;>
    simp [ghostPhaseBorn, globalBirthMemoryBase, ha, hb]
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_coherent_readout_particle {P : Type*} [DecidableEq P]
    {R : P → Type*} (active born : Finset P)
    (q : FiniteOrderedTuple (Σ p, R p)) (hq : GlobalBirthMemoryCoherent active born q)
    (j : Fin q.1) :
    globalBirthMemoryReadout active born q (q.2 j).1 = some (some (some (q.2 j).2)) :=
  ghost_phase_memory_readout_at _ q hq.label_injective j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_coherent_readout_active_support {P : Type*}
    [Fintype P] [DecidableEq P] {R : P → Type*}
    (active born : Finset P) (q : FiniteOrderedTuple (Σ p, R p))
    (hq : GlobalBirthMemoryCoherent active born q) :
    ghostPhaseStateActiveSupport (globalBirthMemoryReadout active born q) = active := by
  classical
  ext p
  rw [ghost_phase_mem_state_active_support]
  by_cases hp : p ∈ univ.image (fun j => (q.2 j).1)
  · have hna : p ∉ active := fun ha => Finset.disjoint_left.mp hq.labels_inactive hp ha
    obtain ⟨j, _, rfl⟩ := mem_image.mp hp
    rw [global_birth_coherent_readout_particle active born q hq j]
    simp only [Option.some_ne_none, false_iff]
    exact hna
  · rw [global_birth_memory_readout_off_labels active born q p hp]
    exact global_birth_memory_base_active_iff active born p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_coherent_readout_born_support {P : Type*}
    [Fintype P] [DecidableEq P] {R : P → Type*}
    (active born : Finset P) (q : FiniteOrderedTuple (Σ p, R p))
    (hq : GlobalBirthMemoryCoherent active born q) :
    ghostPhaseBornSupport (globalBirthMemoryReadout active born q) = born := by
  classical
  ext p
  rw [ghost_phase_mem_born_support]
  by_cases hp : p ∈ univ.image (fun j => (q.2 j).1)
  · have hb := hq.labels_born hp
    obtain ⟨j, _, rfl⟩ := mem_image.mp hp
    rw [global_birth_coherent_readout_particle active born q hq j]
    simp [hb]
  · rw [global_birth_memory_readout_off_labels active born q p hp]
    change ghostPhaseBorn _ ↔ p ∈ born
    rw [global_birth_memory_base_born_iff]
    exact or_iff_right_of_imp (fun ha => hq.active_born ha)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_coherent_readout_pending_support {P : Type*}
    [Fintype P] [DecidableEq P] {R : P → Type*}
    (active born : Finset P) (q : FiniteOrderedTuple (Σ p, R p))
    (hq : GlobalBirthMemoryCoherent active born q) :
    ghostPhasePendingSupport (globalBirthMemoryReadout active born q) =
      univ.image (fun j => (q.2 j).1) := by
  classical
  ext p
  change (p ∈ univ.filter (fun p => ∃ r,
    globalBirthMemoryReadout active born q p = some (some (some r)))) ↔ _
  simp only [mem_filter, mem_univ, true_and]
  by_cases hp : p ∈ univ.image (fun j => (q.2 j).1)
  · have hex : ∃ r, globalBirthMemoryReadout active born q p = some (some (some r)) := by
      obtain ⟨j, _, rfl⟩ := mem_image.mp hp
      exact ⟨(q.2 j).2, global_birth_coherent_readout_particle active born q hq j⟩
    exact iff_of_true hex hp
  · rw [global_birth_memory_readout_off_labels active born q p hp]
    exact iff_of_false (global_birth_memory_base_not_pending active born p) hp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_memory_coherent_of_snapshot {P : Type*}
    [Fintype P] [DecidableEq P] {R : P → Type*}
    (z : (p : P) → GhostPhaseState (R p)) (q : FiniteOrderedTuple (Σ p, R p))
    (hinj : Function.Injective (Sigma.fst ∘ q.2))
    (hsupport : univ.image (fun j => (q.2 j).1) = ghostPhasePendingSupport z) :
    GlobalBirthMemoryCoherent (ghostPhaseStateActiveSupport z) (ghostPhaseBornSupport z) q := by
  refine ⟨hinj, ?_, ?_, ghost_phase_state_active_subset_born z⟩
  · rw [hsupport]
    exact ghost_phase_pending_subset_born z
  · rw [hsupport]
    apply Finset.disjoint_left.mpr
    intro p hp ha
    rw [ghost_phase_mem_state_active_support] at ha
    have hex : ∃ r, z p = some (some (some r)) := by
      simpa only [ghostPhasePendingSupport, mem_filter, mem_univ, true_and] using hp
    obtain ⟨r, hr⟩ := hex
    rw [ha] at hr
    cases hr
section
variable
  {P : Type*}
  [sharedInstance1 : Fintype P]
  [sharedInstance2 : DecidableEq P]
  {R : P → Type*}
  (active born : Finset P)
  (q : FiniteOrderedTuple (Σ p, R p))
  (hq : GlobalBirthMemoryCoherent active born q)
include P sharedInstance1 sharedInstance2 R active born q hq
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_coherent_readout_supported  :
    GhostPhaseReadoutSupported (globalBirthMemoryBase active born) q :=
  ⟨hq.label_injective, (global_birth_coherent_readout_pending_support active born q hq).symm⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_coherent_symmetric_readout
    (F : ((p : P) → GhostPhaseState (R p)) → ℂ) :
    symmetricPhaseReadout (globalBirthMemoryBase active born) F q =
      F (globalBirthMemoryReadout active born q) := by
  classical
  rw [symmetricPhaseReadout, if_pos (global_birth_coherent_readout_supported active born q hq)]
  rfl
end
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_activity_subset_born_of_mask {P : Type*} [Fintype P]
    {R : P → Type*} (a : P → Bool) (w : (p : P) → GhostPhaseState (R p))
    (hw : ghostPhaseMask a w) : ghostPhaseActivitySupport a ⊆ ghostPhaseBornSupport w := by
  classical
  intro p hp
  have ha : a p = true := by simpa [ghostPhaseActivitySupport] using hp
  rw [ghost_phase_mem_born_support]
  have hm := hw p
  cases he : w p <;> simp_all
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_new_run_update {P : Type*} [Fintype P] [DecidableEq P]
    {R : P → Type*} (atgt asrc : P → Bool)
    (w : (p : P) → GhostPhaseState (R p)) (hw : ghostPhaseMask asrc w) :
    ghostPhaseBornSupport w ∪ ghostPhaseNewRunSet atgt asrc =
      ghostPhaseBornSupport w ∪ ghostPhaseActivitySupport atgt := by
  have ha := ghost_phase_activity_subset_born_of_mask asrc w hw
  ext p
  by_cases hs : asrc p = true
  · have hb : p ∈ ghostPhaseBornSupport w := ha (by simp [ghostPhaseActivitySupport, hs])
    simp [hb]
  · have hs' : asrc p = false := Bool.eq_false_iff.mpr hs
    simp [ghostPhaseNewRunSet, ghostPhaseActivitySupport, hs']
end
section
open Finset
section
variable
  {P : Type*}
  [sharedInstance1 : Fintype P]
  [sharedInstance2 : DecidableEq P]
  {R : P → Type*}
  [sharedInstance4 : ∀ p, AddGroup (R p)]
  [sharedInstance5 : ∀ p, DecidableEq (R p)]
  {N t : ℕ}
  (atgt asrc : P → Bool)
  (delta : (p : P) → R p)
  (w : (p : P) → GhostPhaseState (R p))
  (f : DistinctOrderedSupport (Fin N) (ghostPhasePendingSupport w))
  (old : (j : Fin N) → R (f.val j))
  (hold : ∀ j, w (f.val j) = some (some (some (old j))))
  (target : Fin t ↪ P)
  (htarget : univ.image target = ghostPhaseNewRunSet atgt asrc)
  (eligible : Finset (Fin N))
  (heligible : ∀ j, j ∈ eligible ↔ old j = delta (f.val j))
  (hc : ∀ p, ghostPhaseMovingEdgeCompatible (atgt p) (asrc p) (delta p) (w p) = true)
include P sharedInstance1 sharedInstance2 R sharedInstance4 sharedInstance5 N t atgt asrc delta w f old hold target htarget eligible heligible hc
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_required_indices_eligible  :
    univ.filter (fun j => f.val j ∈ univ.image target) ⊆ eligible := by
  intro j hj
  rw [mem_filter, and_iff_right (mem_univ j), htarget] at hj
  have ha : atgt (f.val j) = true ∧ asrc (f.val j) = false := by
    simpa [ghostPhaseNewRunSet] using hj
  have h := hc (f.val j)
  rw [ha.1, ha.2, hold] at h
  apply (heligible j).mpr
  simpa only [ghostPhaseMovingEdgeCompatible, decide_eq_true_eq] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_matching_promotion_exists  :
    ∃ e : distinctPromotedTargetSlots f.val target ↪ eligible,
      ∀ s, f.val (e s).val = target s.val := by
  have hreq := global_birth_required_indices_eligible atgt asrc delta w f old hold
    target htarget eligible heligible hc
  exact ⟨canonicalEligiblePromotion f.val target eligible hreq,
    canonical_eligible_promotion_matches f.val target eligible hreq⟩
end
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_damped_moving_edge_compatible {R : Type*}
    [AddGroup R] [Fintype R] [DecidableEq R]
    (atgt asrc : Bool) (delta : R) (β ρtgt ρsrc : ℝ)
    (z w : GhostPhaseState R) (hw : w.isSome = !asrc)
    (hn : ghostPhaseDampedMovingEdge atgt asrc delta β ρtgt ρsrc z w ≠ 0) :
    ghostPhaseMovingEdgeCompatible atgt asrc delta w = true := by
  cases atgt <;> cases asrc <;>
    rcases z with _ | (_ | (_ | r)) <;> rcases w with _ | (_ | (_ | s)) <;>
    simp_all [ghostPhaseDampedMovingEdge, ghostPhaseMovingEdge,
      ghostPhaseEdge, ghostPhaseGather, ghostPhaseScatter, ghostActiveInput,
      ghostActiveOutput, ghostPhaseDiagonal, ghostPhaseShift, ghostMemoryShift,
      ghostPhaseMovingEdgeCompatible, sub_eq_zero]
  all_goals split_ifs at hn <;> simp_all
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_damped_moving_edge_eq_zero_of_incompatible {R : Type*}
    [AddGroup R] [Fintype R] [DecidableEq R]
    (atgt asrc : Bool) (delta : R) (β ρtgt ρsrc : ℝ)
    (z w : GhostPhaseState R) (hw : w.isSome = !asrc)
    (hc : ghostPhaseMovingEdgeCompatible atgt asrc delta w ≠ true) :
    ghostPhaseDampedMovingEdge atgt asrc delta β ρtgt ρsrc z w = 0 := by
  by_contra hn
  exact hc (ghost_phase_damped_moving_edge_compatible atgt asrc delta β ρtgt ρsrc z w hw hn)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_event_implies_compatible {P : Type*}
    [Fintype P] [DecidableEq P] {R : P → Type*}
    [∀ p, AddGroup (R p)] [∀ p, DecidableEq (R p)] {N t : ℕ}
    (atgt asrc : P → Bool) (delta : (p : P) → R p)
    (w : (p : P) → GhostPhaseState (R p)) (hw : ghostPhaseMask asrc w)
    (hshared : ∀ p, atgt p = true ∧ asrc p = true → delta p = 0)
    (f : DistinctOrderedSupport (Fin N) (ghostPhasePendingSupport w))
    (old : (j : Fin N) → R (f.val j))
    (hold : ∀ j, w (f.val j) = some (some (some (old j))))
    (target : Fin t ↪ P) (htarget : univ.image target = ghostPhaseNewRunSet atgt asrc)
    (eligible : Finset (Fin N))
    (heligible : ∀ j ∈ eligible, old j = delta (f.val j))
    (event : FixedTargetEdgeEvent (Fin t) (Fin N) P eligible)
    (hvalid : GlobalBirthEdgeEventValid (ghostPhaseBornSupport w) f.val target event) :
    ∀ p, ghostPhaseMovingEdgeCompatible (atgt p) (asrc p) (delta p) (w p) = true := by
  have hH : univ.image f.val ⊆ ghostPhaseBornSupport w := by
    rw [distinct_ordered_support_image f]
    exact ghost_phase_pending_subset_born w
  have hv := global_birth_event_implies_fixed_target (ghostPhaseBornSupport w)
    f.val target hH event hvalid
  intro p
  rw [ghost_phase_moving_edge_compatible_iff _ _ _ _ (hw p)]
  refine ⟨hshared p, ?_⟩
  intro hp
  have hpt : p ∈ univ.image target := by
    rw [htarget]
    simp [ghostPhaseNewRunSet, hp.1, hp.2]
  obtain ⟨s, _, hs⟩ := mem_image.mp hpt
  by_cases hsp : s ∈ event.1
  · let j := (event.2.1 ⟨s, hsp⟩).val
    have hj : f.val j = p :=
      (fixed_target_edge_event_matches f.val target event hv ⟨s, hsp⟩).trans hs
    have hh : w (f.val j) = some (some (some (delta (f.val j)))) := by
      rw [hold j, heligible j (event.2.1 ⟨s, hsp⟩).property]
    cases hj
    exact Or.inr hh
  · have hf := fixed_target_edge_event_fresh f.val target event hv
    have he : event.2.2 ⟨s, hsp⟩ = p := (congrFun hf ⟨s, hsp⟩).trans hs
    have hn := hvalid.2 ⟨s, hsp⟩
    rw [he, ghost_phase_mem_born_support] at hn
    exact Or.inl (not_not.mp hn)
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_visit_births_eq_unborn {P : Type*} [Fintype P] [DecidableEq P]
    {R : P → Type*} (a : P → Bool) (y : (p : P) → GhostPhaseState (R p))
    (hy : ghostPhaseMask a y) :
    ghostVisitBirths a y = univ \ ghostPhaseBornSupport y := by
  ext p
  simp only [ghostVisitBirths, mem_filter, mem_univ, true_and, mem_sdiff,
    ghost_phase_mem_born_support, not_not]
  constructor
  · exact And.right
  · intro hp
    refine ⟨?_, hp⟩
    have hm := hy p
    rw [hp] at hm
    cases ha : a p <;> simp_all
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostVisitSurvivingIndices {P : Type*} [DecidableEq P]
    {R : P → Type*} {N : ℕ} (old : Fin N → Σ p, R p) (D : Finset P) :
    Finset (Fin N) := univ.filter (fun j => (old j).1 ∉ D)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def globalBirthVisitOutput {P : Type*} [DecidableEq P]
    {R : P → Type*} {N b : ℕ} (h : (p : P) → R p)
    (old : Fin N → Σ p, R p) (D : Finset P) (birth : Fin b → P) :
    FiniteOrderedTuple (Σ p, R p) :=
  retainedBirthTuple old (ghostVisitSurvivingIndices old D) (fun j => ⟨birth j, h (birth j)⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def globalBirthVisitZeros {P : Type*} [DecidableEq P]
    {R : P → Type*} [∀ p, DecidableEq (R p)] {N : ℕ}
    (h : (p : P) → R p) (old : Fin N → Σ p, R p) : Finset P :=
  (univ.filter (fun j => (old j).2 = h (old j).1)).image (fun j => (old j).1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem retained_birth_tuple_label_image {P Z : Type*} [DecidableEq P]
    {N b : ℕ} (label : Z → P) (old : Fin N → Z) (s : Finset (Fin N))
    (birth : Fin b → Z) :
    univ.image (fun j => label ((retainedBirthTuple old s birth).2 j)) =
      s.image (label ∘ old) ∪ univ.image (label ∘ birth) := by
  ext p
  simp only [mem_image, mem_univ, true_and, mem_union, Function.comp_apply]
  constructor
  · rintro ⟨j, hj⟩
    change Fin (s.card + b) at j
    rw [retained_birth_tuple_apply_index_equiv old s birth j] at hj
    cases e : retainedBirthIndexEquiv s b j with
    | inl k => exact Or.inl ⟨k.val, k.property, by simpa only [e, Sum.elim_inl] using hj⟩
    | inr k => exact Or.inr ⟨k, by simpa only [e, Sum.elim_inr] using hj⟩
  · rintro (⟨j, hj, hp⟩ | ⟨j, hp⟩)
    · refine ⟨(retainedBirthIndexEquiv s b).symm (Sum.inl ⟨j, hj⟩), ?_⟩
      simpa only [retained_birth_tuple_apply_index_equiv_symm, Sum.elim_inl] using hp
    · refine ⟨(retainedBirthIndexEquiv s b).symm (Sum.inr j), ?_⟩
      simpa only [retained_birth_tuple_apply_index_equiv_symm, Sum.elim_inr] using hp
section Batch
variable {P : Type*} [Fintype P] [DecidableEq P] {R : P → Type*}
  [∀ p, DecidableEq (R p)] (a : P → Bool) (h : (p : P) → R p)
  (y : (p : P) → GhostPhaseState (R p)) (hy : ghostPhaseMask a y)
  (D B : Finset P) (hD : D ⊆ ghostVisitDeaths a h y) (hB : B ⊆ ghostVisitBirths a y)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hD hB in
theorem ghost_visit_batch_pending_support :
    ghostPhasePendingSupport (ghostVisitBatchOutput h y D B) =
      (ghostPhasePendingSupport y \ D) ∪ B := by
  have hdis := disjoint_left.mp (ghost_visit_eligible_disjoint a h y)
  ext p
  simp only [ghostPhasePendingSupport, mem_filter, mem_univ, true_and, mem_union, mem_sdiff]
  by_cases hpD : p ∈ D
  · have hpB : p ∉ B := fun hp => hdis (hD hpD) (hB hp)
    simp [ghostVisitBatchOutput, hpD, hpB]
  · by_cases hpB : p ∈ B
    · simp [ghostVisitBatchOutput, hpD, hpB]
    · simp [ghostVisitBatchOutput, hpD, hpB]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hD in
theorem ghost_visit_batch_born_support :
    ghostPhaseBornSupport (ghostVisitBatchOutput h y D B) =
      ghostPhaseBornSupport y ∪ B := by
  ext p
  rw [ghost_phase_mem_born_support, mem_union, ghost_phase_mem_born_support]
  by_cases hpD : p ∈ D
  · have hp := hD hpD
    simp only [ghostVisitDeaths, mem_filter, mem_univ, true_and] at hp
    simp [ghostVisitBatchOutput, hpD, hp.2]
  · by_cases hpB : p ∈ B <;> simp [ghostVisitBatchOutput, hpD, hpB]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hy hD hB in
theorem ghost_visit_batch_mask : ghostPhaseMask a (ghostVisitBatchOutput h y D B) := by
  intro p
  by_cases hpD : p ∈ D
  · have hp := hD hpD
    simp only [ghostVisitDeaths, mem_filter, mem_univ, true_and] at hp
    simp [ghostVisitBatchOutput, hpD, hp.1]
  · by_cases hpB : p ∈ B
    · have hp := hB hpB
      simp only [ghostVisitBirths, mem_filter, mem_univ, true_and] at hp
      simp [ghostVisitBatchOutput, hpD, hpB, hp.1]
    · simpa only [ghostVisitBatchOutput, if_neg hpD, if_neg hpB] using hy p
variable {N b : ℕ} (old : Fin N → Σ p, R p)
  (hsupport : univ.image (fun j => (old j).1) = ghostPhasePendingSupport y)
  (hold : ∀ j, y (old j).1 = some (some (some (old j).2)))
  (birth : Fin b → P) (hbirth : univ.image birth = B)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hD hB hsupport hbirth in
theorem global_birth_visit_output_support :
    univ.image (fun j => ((globalBirthVisitOutput h old D birth).2 j).1) =
      ghostPhasePendingSupport (ghostVisitBatchOutput h y D B) := by
  rw [ghost_visit_batch_pending_support a h y D B hD hB]
  rw [globalBirthVisitOutput, retained_birth_tuple_label_image]
  change (ghostVisitSurvivingIndices old D).image (fun j => (old j).1) ∪
    univ.image birth = _
  rw [hbirth, ← hsupport]
  congr 1
  ext p
  simp only [ghostVisitSurvivingIndices, mem_image, mem_filter, mem_univ, true_and, mem_sdiff]
  constructor
  · rintro ⟨j, hj, rfl⟩
    exact ⟨⟨j, rfl⟩, hj⟩
  · rintro ⟨⟨j, rfl⟩, hj⟩
    exact ⟨j, hj, rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hD hB hold hbirth in
theorem global_birth_visit_output_particle
    (j : Fin (globalBirthVisitOutput h old D birth).1) :
    let q := (globalBirthVisitOutput h old D birth).2 j
    ghostVisitBatchOutput h y D B q.1 = some (some (some q.2)) := by
  dsimp only
  change Fin ((ghostVisitSurvivingIndices old D).card + b) at j
  simp only [globalBirthVisitOutput]
  rw [retained_birth_tuple_apply_index_equiv old (ghostVisitSurvivingIndices old D)
    (fun k => (⟨birth k, h (birth k)⟩ : Σ p, R p)) j]
  generalize he : retainedBirthIndexEquiv (ghostVisitSurvivingIndices old D) b j = k
  cases k with
  | inl k =>
      have hkD : (old k.val).1 ∉ D := by
        simpa only [ghostVisitSurvivingIndices, mem_filter, mem_univ, true_and] using k.property
      have hkB : (old k.val).1 ∉ B := by
        intro hk
        have hb := hB hk
        simp only [ghostVisitBirths, mem_filter, mem_univ, true_and] at hb
        rw [hold k.val] at hb
        simp at hb
      simpa [ghostVisitBatchOutput, hkD, hkB] using hold k.val
  | inr k =>
      have hkB : birth k ∈ B := hbirth ▸ mem_image.mpr ⟨k, mem_univ _, rfl⟩
      have hkD : birth k ∉ D := fun hd =>
        disjoint_left.mp (ghost_visit_eligible_disjoint a h y) (hD hd) (hB hkB)
      simp [ghostVisitBatchOutput, hkD, hkB]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hy hD hB hsupport hold hbirth in
theorem global_birth_visit_output_readout :
    globalBirthMemoryReadout (ghostPhaseActivitySupport a) (ghostPhaseBornSupport y ∪ B)
      (globalBirthVisitOutput h old D birth) = ghostVisitBatchOutput h y D B := by
  rw [← ghost_visit_batch_born_support a h y D B hD]
  exact global_birth_memory_readout_eq_of_mask a _ (ghost_visit_batch_mask a h y hy D B hD hB)
    _ (global_birth_visit_output_support a h y D B hD hB old hsupport birth hbirth)
    (global_birth_visit_output_particle a h y D B hD hB old hold birth hbirth)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hB hold hbirth in
omit [∀ p, DecidableEq (R p)] in
theorem global_birth_visit_output_injective
    (hi : Function.Injective (Sigma.fst ∘ old)) (hb : Function.Injective birth) :
    Function.Injective (Sigma.fst ∘ (globalBirthVisitOutput h old D birth).2) := by
  apply retained_birth_tuple_label_injective Sigma.fst old
    (ghostVisitSurvivingIndices old D) (fun j => ⟨birth j, h (birth j)⟩) hi hb
  intro j _ k heq
  have hkB : birth k ∈ B := hbirth ▸ mem_image.mpr ⟨k, mem_univ _, rfl⟩
  have hjB : (old j).1 ∈ B := heq.symm ▸ hkB
  have hj := hB hjB
  simp only [ghostVisitBirths, mem_filter, mem_univ, true_and] at hj
  simp [hold j] at hj
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hD hB hsupport hold hbirth in
theorem global_birth_visit_output_length
    (hi : Function.Injective (Sigma.fst ∘ old)) (hb : Function.Injective birth) :
    (globalBirthVisitOutput h old D birth).1 =
      (ghostPhasePendingSupport (ghostVisitBatchOutput h y D B)).card :=
  ghost_phase_memory_length_eq _ _
    (global_birth_visit_output_injective a h y D B hB old hold birth hbirth hi hb)
    (global_birth_visit_output_support a h y D B hD hB old hsupport birth hbirth)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hy hD hB hsupport hold hbirth in
theorem global_birth_visit_output_symmetric_readout
    (hi : Function.Injective (Sigma.fst ∘ old)) (hb : Function.Injective birth)
    (F : ((p : P) → GhostPhaseState (R p)) → ℂ) :
    symmetricPhaseReadout
      (globalBirthMemoryBase (ghostPhaseActivitySupport a) (ghostPhaseBornSupport y ∪ B)) F
      (globalBirthVisitOutput h old D birth) = F (ghostVisitBatchOutput h y D B) := by
  exact symmetric_phase_readout_eq_of_reconstruction _ _ F _
    (global_birth_visit_output_injective a h y D B hB old hold birth hbirth hi hb)
    (global_birth_visit_output_support a h y D B hD hB old hsupport birth hbirth)
    (global_birth_visit_output_readout a h y hy D B hD hB old hsupport hold birth hbirth)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hy hsupport hold in
theorem global_birth_visit_zeros_eq : globalBirthVisitZeros h old = ghostVisitDeaths a h y := by
  ext p
  simp only [globalBirthVisitZeros, mem_image, mem_filter, mem_univ, true_and,
    ghostVisitDeaths]
  constructor
  · rintro ⟨j, hj, rfl⟩
    have hp : y (old j).1 = some (some (some (h (old j).1))) := by rw [hold j, hj]
    refine ⟨?_, hp⟩
    have hm := hy (old j).1
    rw [hp] at hm
    cases ha : a (old j).1 <;> simp_all
  · rintro ⟨_, hp⟩
    have hmem : p ∈ ghostPhasePendingSupport y := by
      simp only [ghostPhasePendingSupport, mem_filter, mem_univ, true_and]
      exact ⟨h p, hp⟩
    rw [← hsupport] at hmem
    obtain ⟨j, _, rfl⟩ := mem_image.mp hmem
    refine ⟨j, ?_, rfl⟩
    exact Option.some.inj (Option.some.inj (Option.some.inj ((hold j).symm.trans hp)))
end Batch
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem distinct_unrestricted_global_birth_phase_row {P : Type*}
    [Fintype P] [DecidableEq P] {R : P → Type*}
    [∀ p, AddGroup (R p)] [∀ p, Fintype (R p)] [∀ p, DecidableEq (R p)]
    {N t : ℕ} (atgt asrc : P → Bool) (delta : (p : P) → R p)
    (w : (p : P) → GhostPhaseState (R p)) (hw : ghostPhaseMask asrc w)
    (source target : Fin t ↪ P)
    (hsource : univ.image source = ghostPhaseActivitySupport asrc \ ghostPhaseActivitySupport atgt)
    (htarget : univ.image target = ghostPhaseNewRunSet atgt asrc)
    (f : DistinctOrderedSupport (Fin N) (ghostPhasePendingSupport w))
    (old : (j : Fin N) → R (f.val j))
    (hold : ∀ j, w (f.val j) = some (some (some (old j))))
    (eligible : Finset (Fin N)) (e : distinctPromotedTargetSlots f.val target ↪ eligible)
    (hmatch : ∀ s : distinctPromotedTargetSlots f.val target, f.val (e s).val = target s.val)
    (hc : ∀ p, ghostPhaseMovingEdgeCompatible (atgt p) (asrc p) (delta p) (w p) = true)
    (β : P → ℝ) (ρ V : ℝ) (B : ℕ)
    (F : ((p : P) → GhostPhaseState (R p)) → ℂ) :
    unrestrictedEdgeAction source (fun j => (⟨f.val j, old j⟩ : Σ p, R p)) Sigma.fst
      (fun p => ⟨p, 0⟩) (unrestrictedPhaseTransport delta) (fun z => z.2 = 0)
      (fun p => β p / V) ρ V eligible B
      (fun _stores promotions g fresh =>
        if GlobalBirthEdgeEventValid (ghostPhaseBornSupport w) f.val target
          ⟨promotions, g, fresh⟩ then 1 else 0)
      (fun target q => symmetricPhaseReadout
        (globalBirthMemoryBase (ghostPhaseActivitySupport atgt)
          (ghostPhaseBornSupport w ∪ univ.image target)) F q) =
      ∑ z, ((∏ p, (if atgt p && !(asrc p) then V⁻¹ else 1) *
        ghostPhaseDampedMovingEdge (atgt p) (asrc p) (delta p) (β p) ρ ρ (z p) (w p) : ℝ) : ℂ) *
        (if (ghostPhasePendingSupport z).card ≤ B then F z else 0) := by
  simp_rw [global_birth_event_valid_iff_fixed_target atgt asrc delta w hw f target htarget hc]
  have hsrc : ∀ j, asrc (source j) = true ∧ atgt (source j) = false := by
    intro j
    have hj : source j ∈ univ.image source := mem_image.mpr ⟨j, mem_univ _, rfl⟩
    rw [hsource] at hj
    simpa [ghostPhaseActivitySupport] using hj
  have he := distinct_phase_event_selected atgt asrc w hw f target htarget eligible e hmatch
  rw [unrestricted_fixed_target_phase_coefficients atgt asrc delta w hw source target
    (fun j => (hsrc j).1) (fun j => (hsrc j).2) htarget f old hold eligible e hmatch hc β ρ V B
    (fun _ _ _ _ => 1)]
  rw [ghost_phase_measured_edge_complex_slots atgt asrc delta β ρ ρ V w hw source hsource]
  simp only [powerset_univ]
  apply sum_congr rfl
  intro stores _
  simp only [mul_one]
  rw [htarget, global_birth_new_run_update atgt asrc w hw]
  rw [global_birth_selected_edge_symmetric_readout source stores _ atgt asrc delta w hw
    (fun j => (hsrc j).1) (fun j _ => (hsrc j).2) f old e he hold F,
    distinct_unrestricted_output_length source stores _ atgt asrc delta w hw
      (fun j => (hsrc j).1) (fun j _ => (hsrc j).2) f old e he]
  rw [ghost_phase_run_normalized_edge_fresh_measure atgt asrc
    (distinctUnrestrictedStorageChoice source stores) delta β ρ ρ V w hw
      (distinct_unrestricted_storage_allowed source stores atgt asrc
        (fun j => (hsrc j).1) (fun j _ => (hsrc j).2))]
  rfl
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_transition_measured_births_complex {P : Type*}
    [Fintype P] [DecidableEq P] {R : P → Type*}
    [∀ p, Fintype (R p)] [∀ p, DecidableEq (R p)]
    (a : P → Bool) (h : (p : P) → R p) (β : P → ℝ)
    (η V ρ : ℝ) (hV : V ≠ 0)
    (y : (p : P) → GhostPhaseState (R p)) (hy : ghostPhaseMask a y)
    (F : ((p : P) → GhostPhaseState (R p)) → ℂ) :
    (∑ x, ((∏ p, ghostPhaseDampedVisit (a p) (h p) η (β p) ρ (x p) (y p) : ℝ) : ℂ) * F x) =
      ∑ D ∈ (ghostVisitDeaths a h y).powerset,
        ∑ b ∈ range ((ghostVisitBirths a y).card + 1),
          ∑ f : Fin b ↪ ghostVisitBirths a y,
            ((((-η / ρ) ^ D.card * ((1 - η) / ρ ^ 2) ^ (ghostVisitDeaths a h y \ D).card) *
              ((-η * V / ρ) ^ b * (∏ j, β (f j).val / V)) / (b.factorial : ℝ) : ℝ) : ℂ) *
              F (ghostVisitBatchOutput h y D ((distinctBirthRange f).map
                (Function.Embedding.subtype (fun p => p ∈ ghostVisitBirths a y)))) := by
  have hr (G : ((p : P) → GhostPhaseState (R p)) → ℝ) :=
    ghost_phase_transition_measured_births a h β η V ρ hV y hy G
  apply Complex.ext
  · simpa only [Complex.re_sum, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, sub_zero, prod_const, sum_div, mul_sum,
      div_mul_eq_mul_div, mul_div_assoc, mul_assoc] using hr (fun x => (F x).re)
  · simpa only [Complex.im_sum, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      zero_mul, add_zero, prod_const, sum_div, mul_sum,
      div_mul_eq_mul_div, mul_div_assoc, mul_assoc] using hr (fun x => (F x).im)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def globalVisitBirthRange {P : Type*} (U : Finset P) {b : ℕ}
    (f : Fin b ↪ U) : Finset P :=
  (distinctBirthRange f).map (Function.Embedding.subtype (fun p => p ∈ U))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_visit_birth_range_image {P : Type*} [DecidableEq P]
    (U : Finset P) {b : ℕ} (f : Fin b ↪ U) :
    univ.image (fun j => (f j).val) = globalVisitBirthRange U f := by
  ext p
  simp [globalVisitBirthRange, distinctBirthRange]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_visit_birth_range_subset {P : Type*}
    (U : Finset P) {b : ℕ} (f : Fin b ↪ U) : globalVisitBirthRange U f ⊆ U := by
  intro p hp
  exact property_of_mem_map_subtype (distinctBirthRange f) hp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def globalBirthGhostVisitRow {P : Type*} [Fintype P] [DecidableEq P]
    {R : P → Type*} [∀ p, DecidableEq (R p)] {N : ℕ}
    (h : (p : P) → R p) (β : P → ℝ) (η V ρ : ℝ) (cap : ℕ)
    (active H : Finset P) (old : Fin N → Σ p, R p)
    (F : ((p : P) → GhostPhaseState (R p)) → ℂ) : ℂ :=
  ∑ D ∈ (globalBirthVisitZeros h old).powerset,
    ∑ b ∈ range ((univ \ H).card + 1), ∑ f : Fin b ↪ ↥((univ : Finset P) \ H),
      ((((-η / ρ) ^ D.card * ((1 - η) / ρ ^ 2) ^ (globalBirthVisitZeros h old \ D).card) *
        ((-η * V / ρ) ^ b * (∏ j, β (f j).val / V)) / (b.factorial : ℝ) : ℝ) : ℂ) *
      (if (globalBirthVisitOutput h old D (fun j => (f j).val)).1 ≤ cap then
        symmetricPhaseReadout (globalBirthMemoryBase active
          (H ∪ globalVisitBirthRange (univ \ H) f)) F
          (globalBirthVisitOutput h old D (fun j => (f j).val)) else 0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_ghost_visit_row_eq {P : Type*} [Fintype P] [DecidableEq P]
    {R : P → Type*} [∀ p, Fintype (R p)] [∀ p, DecidableEq (R p)] {N : ℕ}
    (a : P → Bool) (h : (p : P) → R p) (β : P → ℝ)
    (η V ρ : ℝ) (hV : V ≠ 0) (cap : ℕ)
    (y : (p : P) → GhostPhaseState (R p)) (hy : ghostPhaseMask a y)
    (old : Fin N → Σ p, R p)
    (hi : Function.Injective (Sigma.fst ∘ old))
    (hsupport : univ.image (fun j => (old j).1) = ghostPhasePendingSupport y)
    (hold : ∀ j, y (old j).1 = some (some (some (old j).2)))
    (H : Finset P) (hH : H = ghostPhaseBornSupport y)
    (F : ((p : P) → GhostPhaseState (R p)) → ℂ) :
    globalBirthGhostVisitRow h β η V ρ cap (ghostPhaseActivitySupport a) H old F =
      ∑ x, ((∏ p, ghostPhaseDampedVisit (a p) (h p) η (β p) ρ (x p) (y p) : ℝ) : ℂ) *
        (if (ghostPhasePendingSupport x).card ≤ cap then F x else 0) := by
  subst H
  have hu := ghost_visit_births_eq_unborn a y hy
  have hz := global_birth_visit_zeros_eq a h y hy old hsupport hold
  rw [ghost_phase_transition_measured_births_complex a h β η V ρ hV y hy]
  unfold globalBirthGhostVisitRow
  rw [hz, ← hu]
  apply sum_congr rfl
  intro D hD
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro f _
  congr 1
  have hf : Function.Injective (fun j => (f j).val) := by
    intro j k hjk
    exact f.injective (Subtype.ext hjk)
  have hB := global_visit_birth_range_subset (ghostVisitBirths a y) f
  have hbi := global_visit_birth_range_image (ghostVisitBirths a y) f
  have hl := global_birth_visit_output_length a h y D
    (globalVisitBirthRange (ghostVisitBirths a y) f) (mem_powerset.mp hD) hB
    old hsupport hold (fun j => (f j).val) hbi hi hf
  rw [hl]
  have hr := global_birth_visit_output_symmetric_readout a h y hy D
    (globalVisitBirthRange (ghostVisitBirths a y) f) (mem_powerset.mp hD) hB
    old hsupport hold (fun j => (f j).val) hbi hi hf F
  convert congrArg (fun v : ℂ =>
    if (ghostPhasePendingSupport (ghostVisitBatchOutput h y D
      (globalVisitBirthRange (ghostVisitBirths a y) f))).card ≤ cap then v else 0) hr using 1
  congr 1
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def globalBirthCoherentSupport {P : Type*} [Fintype P] [DecidableEq P]
    {R : P → Type*} (A H : Finset P) (q : FiniteOrderedTuple (Σ p, R p))
    (hq : GlobalBirthMemoryCoherent A H q) :
    DistinctOrderedSupport (Fin q.1) (ghostPhasePendingSupport (globalBirthMemoryReadout A H q)) :=
  ⟨⟨fun j => (q.2 j).1, hq.label_injective⟩, by
    intro p
    rw [global_birth_coherent_readout_pending_support A H q hq]
    simp only [mem_image, mem_univ, true_and]
    rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_coherent_readout_mask {P : Type*} [Fintype P] [DecidableEq P]
    {R : P → Type*} (a : P → Bool) (H : Finset P) (q : FiniteOrderedTuple (Σ p, R p))
    (hq : GlobalBirthMemoryCoherent (ghostPhaseActivitySupport a) H q) :
    ghostPhaseMask a (globalBirthMemoryReadout (ghostPhaseActivitySupport a) H q) := by
  have he := global_birth_coherent_readout_active_support (ghostPhaseActivitySupport a) H q hq
  intro p
  have hp : globalBirthMemoryReadout (ghostPhaseActivitySupport a) H q p = none ↔ a p = true := by
    rw [← ghost_phase_mem_state_active_support, he]
    simp [ghostPhaseActivitySupport]
  cases ha : a p <;>
    cases hz : globalBirthMemoryReadout (ghostPhaseActivitySupport a) H q p <;>
    simp_all
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem distinct_unrestricted_complete_global_birth_phase_row {P : Type*}
    [Fintype P] [DecidableEq P] {R : P → Type*}
    [∀ p, AddGroup (R p)] [∀ p, Fintype (R p)] [∀ p, DecidableEq (R p)]
    {N t : ℕ} (atgt asrc : P → Bool) (delta : (p : P) → R p)
    (w : (p : P) → GhostPhaseState (R p)) (hw : ghostPhaseMask asrc w)
    (hshared : ∀ p, atgt p = true ∧ asrc p = true → delta p = 0)
    (source target : Fin t ↪ P)
    (hsource : univ.image source = ghostPhaseActivitySupport asrc \ ghostPhaseActivitySupport atgt)
    (htarget : univ.image target = ghostPhaseNewRunSet atgt asrc)
    (f : DistinctOrderedSupport (Fin N) (ghostPhasePendingSupport w))
    (old : (j : Fin N) → R (f.val j))
    (hold : ∀ j, w (f.val j) = some (some (some (old j))))
    (eligible : Finset (Fin N))
    (heligible : ∀ j, j ∈ eligible ↔ old j = delta (f.val j))
    (β : P → ℝ) (ρ V : ℝ) (B : ℕ)
    (F : ((p : P) → GhostPhaseState (R p)) → ℂ) :
    unrestrictedEdgeAction source (fun j => (⟨f.val j, old j⟩ : Σ p, R p)) Sigma.fst
      (fun p => ⟨p, 0⟩) (unrestrictedPhaseTransport delta) (fun z => z.2 = 0)
      (fun p => β p / V) ρ V eligible B
      (fun _stores promotions g fresh =>
        if GlobalBirthEdgeEventValid (ghostPhaseBornSupport w) f.val target
          ⟨promotions, g, fresh⟩ then 1 else 0)
      (fun target q => symmetricPhaseReadout
        (globalBirthMemoryBase (ghostPhaseActivitySupport atgt)
          (ghostPhaseBornSupport w ∪ univ.image target)) F q) =
      ∑ z, ((∏ p, (if atgt p && !(asrc p) then V⁻¹ else 1) *
        ghostPhaseDampedMovingEdge (atgt p) (asrc p) (delta p) (β p) ρ ρ (z p) (w p) : ℝ) : ℂ) *
        (if (ghostPhasePendingSupport z).card ≤ B then F z else 0) := by
  by_cases hc : ∀ p, ghostPhaseMovingEdgeCompatible (atgt p) (asrc p) (delta p) (w p) = true
  · obtain ⟨e, he⟩ := global_birth_matching_promotion_exists atgt asrc delta w f old hold
      target htarget eligible heligible hc
    exact distinct_unrestricted_global_birth_phase_row atgt asrc delta w hw source target
      hsource htarget f old hold eligible e he hc β ρ V B F
  · have hvalid : ∀ event : FixedTargetEdgeEvent (Fin t) (Fin N) P eligible,
        ¬GlobalBirthEdgeEventValid (ghostPhaseBornSupport w) f.val target event := by
      intro event hv
      apply hc
      exact global_birth_event_implies_compatible atgt asrc delta w hw hshared f old hold
        target htarget eligible (fun j hj => (heligible j).mp hj) event hv
    have hout : ∀ z : (p : P) → GhostPhaseState (R p),
        (∏ p, (if atgt p && !(asrc p) then V⁻¹ else 1) *
          ghostPhaseDampedMovingEdge (atgt p) (asrc p) (delta p) (β p) ρ ρ (z p) (w p) : ℝ) = 0 := by
      intro z
      obtain ⟨p, hp⟩ := not_forall.mp hc
      apply prod_eq_zero (mem_univ p)
      rw [ghost_phase_damped_moving_edge_eq_zero_of_incompatible
        (atgt p) (asrc p) (delta p) (β p) ρ ρ (z p) (w p) (hw p) hp, mul_zero]
    simp only [unrestrictedEdgeAction, hvalid, if_false, mul_zero, zero_mul, sum_const_zero,
      hout, Complex.ofReal_zero]
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def globalBirthVisitZeroIndices {P : Type*} {R : P → Type*}
    [∀ p, DecidableEq (R p)] {N : ℕ} (h : (p : P) → R p)
    (old : Fin N → Σ p, R p) : Finset (Fin N) :=
  univ.filter (fun j => (old j).2 = h (old j).1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_visit_zero_labels {P : Type*} [DecidableEq P]
    {R : P → Type*} [∀ p, DecidableEq (R p)] {N : ℕ}
    (h : (p : P) → R p) (old : Fin N → Σ p, R p) :
    globalBirthVisitZeros h old =
      (globalBirthVisitZeroIndices h old).image (fun j => (old j).1) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_visit_death_subset_sum {J P M : Type*}
    [DecidableEq J] [DecidableEq P] [AddCommMonoid M]
    (Z : Finset J) (label : J → P) (hi : Function.Injective label)
    (F : Finset P → M) :
    (∑ T ∈ Z.powerset, F (T.image label)) = ∑ D ∈ (Z.image label).powerset, F D := by
  rw [powerset_image, sum_image]
  intro T _ U _ hTU
  exact (image_injective hi) hTU
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_visit_death_counts {J P : Type*} [DecidableEq J] [DecidableEq P]
    (Z T : Finset J) (label : J → P) (hi : Function.Injective label) :
    (T.image label).card = T.card ∧
      (Z.image label \ T.image label).card = (Z \ T).card := by
  constructor
  · exact card_image_of_injective _ hi
  · rw [← image_sdiff Z T hi, card_image_of_injective _ hi]
end
end Bounty
end
