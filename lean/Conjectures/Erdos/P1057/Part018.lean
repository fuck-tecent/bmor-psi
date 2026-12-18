import Conjectures.Erdos.P1057.Part017

section
namespace Bounty
open scoped Topology BigOperators
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fullActivePermutation {G : Type*} {P Z : G → Type*} {M : G → ℕ} {B : ℕ}
    (τ : FullActiveSlotPermutations M) :
    ProductBoundedOrderedState P Z M B ≃ ProductBoundedOrderedState P Z M B where
  toFun x g := ((x g).1 ∘ τ g, (x g).2)
  invFun x g := ((x g).1 ∘ (τ g).symm, (x g).2)
  left_inv x := by
    funext g
    apply Prod.ext
    · funext i
      exact congrArg (x g).1 ((τ g).apply_symm_apply i)
    · rfl
  right_inv x := by
    funext g
    apply Prod.ext
    · funext i
      exact congrArg (x g).1 ((τ g).symm_apply_apply i)
    · rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fullActivePermutation_weight {G : Type*} [Fintype G]
    {P Z : G → Type*} {M : G → ℕ} {B : ℕ}
    (μ : ∀ g, P g → ℝ) (ν : ∀ g, Z g → ℝ) (τ : FullActiveSlotPermutations M)
    (x : ProductBoundedOrderedState P Z M B) :
    productMemoryWeight μ ν (fullActivePermutation τ x) = productMemoryWeight μ ν x := by
  apply prod_congr rfl
  intro g _
  change (∏ i, μ g ((x g).1 (τ g i))) * boundedOrderedMemoryWeight (ν g) (x g).2 =
    (∏ i, μ g ((x g).1 i)) * boundedOrderedMemoryWeight (ν g) (x g).2
  exact congrArg (fun r : ℝ => r * boundedOrderedMemoryWeight (ν g) (x g).2)
    (Equiv.prod_comp (τ g) (fun i => μ g ((x g).1 i)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fullActivePermutation_total_memory {G : Type*} [Fintype G]
    {P Z : G → Type*} {M : G → ℕ} {B : ℕ} (τ : FullActiveSlotPermutations M)
    (x : ProductBoundedOrderedState P Z M B) :
    productTotalMemory (fullActivePermutation τ x) = productTotalMemory x := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fullActivePermutation_memory_permute {G : Type*} [DecidableEq G]
    {P Z : G → Type*} {M : G → ℕ} {B : ℕ} (τ : FullActiveSlotPermutations M)
    (x : ProductBoundedOrderedState P Z M B) (g : G)
    (σ : Equiv.Perm (Fin (x g).2.1.val)) :
    fullActivePermutation τ (productMemoryPermuteAt x g σ) =
      productMemoryPermuteAt (fullActivePermutation τ x) g σ := by
  funext h
  by_cases hh : h = g
  · subst h
    change (((productMemoryPermuteAt x g σ) g).1 ∘ τ g,
      ((productMemoryPermuteAt x g σ) g).2) = _
    simp only [productMemoryPermuteAt, Function.update_self]
    rfl
  · change (((productMemoryPermuteAt x g σ) h).1 ∘ τ h,
      ((productMemoryPermuteAt x g σ) h).2) = _
    simp only [productMemoryPermuteAt, Function.update_of_ne hh]
    rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fullActivePermutation_symmetric {G : Type*} [DecidableEq G]
    {P Z : G → Type*} {M : G → ℕ} {B : ℕ} (τ : FullActiveSlotPermutations M)
    (f : ProductBoundedOrderedState P Z M B → ℂ) (hf : ProductMemorySymmetric f) :
    ProductMemorySymmetric (fun x => f (fullActivePermutation τ x)) := by
  intro x g σ
  change f (fullActivePermutation τ (productMemoryPermuteAt x g σ)) =
    f (fullActivePermutation τ x)
  rw [fullActivePermutation_memory_permute τ x g σ]
  exact hf (fullActivePermutation τ x) g σ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fullActivePermutation_energy {G : Type*} [Fintype G] [DecidableEq G]
    {P Z : G → Type*} [∀ g, Fintype (P g)] [∀ g, Fintype (Z g)]
    {M : G → ℕ} {B : ℕ} (μ : ∀ g, P g → ℝ) (ν : ∀ g, Z g → ℝ)
    (τ : FullActiveSlotPermutations M) (f : ProductBoundedOrderedState P Z M B → ℂ) :
    finiteWeightedEnergy (productMemoryWeight μ ν) (fun x => f (fullActivePermutation τ x)) =
      finiteWeightedEnergy (productMemoryWeight μ ν) f := by
  have h := Equiv.sum_comp (fullActivePermutation τ)
    (fun x => productMemoryWeight μ ν x * ‖f x‖ ^ 2)
  simpa only [finiteWeightedEnergy, fullActivePermutation_weight] using h
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def promotionEligibilityInclusion {A J : Type*} {small large : Finset J}
    (h : small ⊆ large) (e : A ↪ small) : A ↪ large :=
  ⟨fun a => ⟨(e a).val, h (e a).property⟩,
    fun _ _ he => e.injective (Subtype.ext (congrArg (fun x : large => x.val) he))⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem promotion_eligibility_inclusion_injective {A J : Type*}
    {small large : Finset J} (h : small ⊆ large) :
    Function.Injective (promotionEligibilityInclusion (A := A) h) := by
  intro e f he
  ext a
  exact congrArg (fun x : large => x.val) (congrArg (fun k : A ↪ large => k a) he)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem promotion_eligibility_sum_restrict {A J M : Type*}
    [Fintype A] [AddCommMonoid M] {small large : Finset J}
    (h : small ⊆ large) (F : (A ↪ large) → M)
    (hzero : ∀ e, (∃ a, (e a).val ∉ small) → F e = 0) :
    (∑ e : A ↪ small, F (promotionEligibilityInclusion h e)) =
      ∑ e : A ↪ large, F e := by
  classical
  apply Fintype.sum_of_injective (promotionEligibilityInclusion h)
    (promotion_eligibility_inclusion_injective h)
  · intro e he
    apply hzero e
    by_contra! hn
    apply he
    refine ⟨⟨fun a => ⟨(e a).val, hn a⟩, ?_⟩, ?_⟩
    · intro a b hab
      exact e.injective (Subtype.ext (congrArg (fun x : small => x.val) hab))
    · ext a
      rfl
  · intro e
    rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_edge_action_restrict_eligibility {P Z : Type*}
    [Fintype P] {t N : ℕ}
    (source : Fin t → P) (old : Fin N → Z) (label : Z → P)
    (seed : P → Z) (transport : Z → Z) (hit : Z → Prop) (μ : P → ℝ)
    (ρ V : ℝ) (small large : Finset (Fin N)) (h : small ⊆ large) (B : ℕ)
    (phase : ∀ (_stores promotions : Finset (Fin t)),
      (promotions ↪ large) → UnrestrictedFreshLabels P promotions → ℂ)
    (hzero : ∀ stores promotions e fresh,
      (∃ a, (e a).val ∉ small) → phase stores promotions e fresh = 0)
    (F : (Fin t → P) → FiniteOrderedTuple Z → ℂ) :
    unrestrictedEdgeAction source old label seed transport hit μ ρ V small B
      (fun stores promotions e fresh =>
        phase stores promotions (promotionEligibilityInclusion h e) fresh) F =
    unrestrictedEdgeAction source old label seed transport hit μ ρ V large B phase F := by
  unfold unrestrictedEdgeAction
  apply sum_congr rfl
  intro stores _
  apply sum_congr rfl
  intro promotions _
  apply promotion_eligibility_sum_restrict h
    (fun e => ∑ fresh : UnrestrictedFreshLabels P promotions,
      (unrestrictedEdgeEventMass source old seed transport hit μ ρ V stores promotions e fresh : ℂ) *
        phase stores promotions e fresh *
          (if (unrestrictedEdgeOutput source old seed transport stores promotions e).1 ≤ B then
            F (unrestrictedEdgeTarget old label promotions e fresh)
              (unrestrictedEdgeOutput source old seed transport stores promotions e) else 0))
  intro e he
  apply sum_eq_zero
  intro fresh _
  rw [hzero stores promotions e fresh he]
  simp only [mul_zero, zero_mul]
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_edge_action_cutoff_congr {P Z : Type*} [Fintype P] {t N : ℕ}
    (source : Fin t → P) (old : Fin N → Z) (label : Z → P)
    (seed : P → Z) (transport : Z → Z) (hit : Z → Prop) (μ : P → ℝ)
    (ρ V : ℝ) (eligible : Finset (Fin N)) (B : ℕ)
    (phase : ∀ (_stores promotions : Finset (Fin t)),
      (promotions ↪ eligible) → UnrestrictedFreshLabels P promotions → ℂ)
    (F K : (Fin t → P) → FiniteOrderedTuple Z → ℂ)
    (hFK : ∀ target q, q.1 ≤ B → F target q = K target q) :
    unrestrictedEdgeAction source old label seed transport hit μ ρ V eligible B phase F =
      unrestrictedEdgeAction source old label seed transport hit μ ρ V eligible B phase K := by
  unfold unrestrictedEdgeAction
  apply sum_congr rfl
  intro stores _
  apply sum_congr rfl
  intro promotions _
  apply sum_congr rfl
  intro e _
  apply sum_congr rfl
  intro fresh _
  congr 1
  split_ifs with hq
  · exact hFK _ _ hq
  · rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_residue_action_raw_event_sum {P : Type*} [Fintype P]
    (n : P → ℕ) (Δ D : ℤ) (μ : P → ℝ) (ρ V : ℝ) (t B : ℕ)
    (phase : UnrestrictedBoundedPhase n Δ D t B)
    (F : (Fin t → P) → FiniteOrderedTuple (UnrestrictedResidueParticle n) → ℂ)
    (s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B) :
    unrestrictedResidueEdgeAction n Δ D s.1 s.2.2 μ ρ V B (phase s) F =
      ∑ e : UnrestrictedBoundedEvent n Δ D t B s,
        (unrestrictedBoundedEventWeight n Δ D μ ρ V t B s e : ℂ) *
          phase s e.1 e.2.1 e.2.2.1 e.2.2.2 *
          F (unrestrictedBoundedEventTarget n Δ D t B s e).1
            (boundedOrderedTupleToFinite (unrestrictedBoundedEventTarget n Δ D t B s e).2) := by
  let f : BoundedOrderedState P (UnrestrictedResidueParticle n) t B → ℂ :=
    fun u => F u.1 (boundedOrderedTupleToFinite u.2)
  have he : unrestrictedResidueEdgeAction n Δ D s.1 s.2.2 μ ρ V B (phase s) F =
      unrestrictedBoundedOperator n Δ D μ ρ V t B phase f s := by
    unfold unrestrictedBoundedOperator unrestrictedBoundedAction unrestrictedResidueEdgeAction
    apply unrestricted_edge_action_cutoff_congr
    intro target q hq
    rw [boundedOrderedZeroExtension_of_le _ _ _ hq]
    rfl
  rw [he, unrestricted_bounded_operator_eq_event_sum]
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_unshared_source_not_dvd {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (C : G → Finset (Fin J))
    (L : PhysicalMarkLists P J ell) (aux : PhysicalAuxLabels P C)
    (hP : ∀ g p, p ∈ P g → Nat.Prime p)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (havoid : physicalAuxAvoids C aux L) (g : G)
    (i : Fin (ell + (C g).card)) :
    ¬ ((physicalGroupUnsharedEmbedding C L g i).val : ℤ) ∣
      (physicalD C L aux : ℤ) := by
  rw [Int.natCast_dvd_natCast]
  exact physical_unshared_mark_not_dvd_D C L aux hP hdis havoid g
    (physicalGroupUnsharedIndex (ell := ell) (C g) i).val
    (physicalGroupUnsharedIndex (ell := ell) (C g) i).property
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_unshared_target_not_dvd {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (C : G → Finset (Fin J))
    (L R : PhysicalMarkLists P J ell) (aux : PhysicalAuxLabels P C)
    (hlist : physicalListAdmissible C aux L R)
    (hP : ∀ g p, p ∈ P g → Nat.Prime p)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (g : G) (i : Fin (ell + (C g).card)) :
    ¬ ((physicalGroupUnsharedEmbedding C R g i).val : ℤ) ∣
      (physicalD C L aux : ℤ) := by
  rw [physical_D_eq_of_shared C hlist.1 aux]
  exact physical_group_unshared_source_not_dvd C R aux hP hdis hlist.2.2 g i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_phase_delta_as_integer_step {G : Type*}
    {P : G → Finset ℕ} (a b k D : ℤ) (hstep : b = a + k * D) (g : G) :
    physicalGroupPhaseDelta (P := P) a b g =
      fun p : ↥(P g) => ((-k * D : ℤ) : ZMod p.val) := by
  funext p
  unfold physicalGroupPhaseDelta
  congr 1
  rw [hstep]
  ring
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_prime_reciprocal_shell_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ w : ℝ, 1 < w → primeBandHarmonic w (w^2) ≤ C := by
  obtain ⟨vmin, vmax, t0, _, hvmax, _, hlarge⟩ :=
    exists_primeBandHarmonic_threshold (by norm_num : (1 : ℝ) < 2)
  let M := primeBandHarmonic 0 (Real.exp (2*t0))
  have hM : 0 ≤ M := primeBandHarmonic_nonneg _ _
  refine ⟨vmax + M, add_nonneg hvmax.le hM, ?_⟩
  intro w hw
  have hw0 : 0 < w := zero_lt_one.trans hw
  have he : Real.exp (2 * Real.log w) = w^2 := by
    rw [two_mul, Real.exp_add, Real.exp_log hw0, pow_two]
  by_cases ht : t0 ≤ Real.log w
  · have hb := (hlarge (Real.log w) ht).2
    rw [Real.exp_log hw0, he] at hb
    exact hb.trans (le_add_of_nonneg_right hM)
  · have hwtop : w^2 ≤ Real.exp (2*t0) := by
      rw [← he]
      apply Real.exp_le_exp.mpr
      linarith
    have hsub : primeBand w (w^2) ⊆ primeBand 0 (Real.exp (2*t0)) := by
      intro p hp
      obtain ⟨hp, hwp, hpw⟩ := (mem_primeBand_iff hw0.le (sq_nonneg w) p).mp hp
      exact (mem_primeBand_iff le_rfl (Real.exp_pos _).le p).mpr
        ⟨hp, hw0.trans hwp, hpw.trans hwtop⟩
    have hb : primeBandHarmonic w (w^2) ≤ M :=
      sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
    exact hb.trans (le_add_of_nonneg_left hvmax.le)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_prime_reciprocal_shell_le_band (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {w : ℝ} (hw : 1 < w) :
    (∑ p ∈ P.filter (fun p : ℕ => w < (p : ℝ) ∧ (p : ℝ) ≤ w^2), 1 / (p : ℝ)) ≤
      primeBandHarmonic w (w^2) := by
  have hsub : P.filter (fun p : ℕ => w < (p : ℝ) ∧ (p : ℝ) ≤ w^2) ⊆
      primeBand w (w^2) := by
    intro p hp
    obtain ⟨hp, hlo, hhi⟩ := mem_filter.mp hp
    exact (mem_primeBand_iff (zero_lt_one.trans hw).le (sq_nonneg w) p).mpr
      ⟨hP p hp, hlo, hhi⟩
  exact sum_le_sum_of_subset_of_nonneg hsub (fun p _ _ => by positivity)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_finite_prime_reciprocal_shell_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
      ∀ w : ℝ, 1 < w →
        (∑ p ∈ P.filter (fun p : ℕ => w < (p : ℝ) ∧ (p : ℝ) ≤ w^2), 1 / (p : ℝ)) ≤ C := by
  obtain ⟨C, hC, hbound⟩ := exists_prime_reciprocal_shell_bound
  refine ⟨C, hC, ?_⟩
  intro P hP w hw
  exact (finite_prime_reciprocal_shell_le_band P hP hw).trans (hbound w hw)
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem interval_multiples_card (A B d : ℕ) (hAB : A ≤ B) :
    ((Ioc A B).filter (fun n => d ∣ n)).card = B / d - A / d := by
  have hd : Disjoint ((Ioc 0 A).filter (fun n => d ∣ n))
      ((Ioc A B).filter (fun n => d ∣ n)) :=
    (Ioc_disjoint_Ioc_of_le (le_refl A)).mono (filter_subset _ _) (filter_subset _ _)
  have hu : ((Ioc 0 A).filter (fun n => d ∣ n)) ∪
      ((Ioc A B).filter (fun n => d ∣ n)) = (Ioc 0 B).filter (fun n => d ∣ n) := by
    rw [← filter_union, Ioc_union_Ioc_eq_Ioc (Nat.zero_le A) hAB]
  have hcard := card_union_of_disjoint hd
  rw [hu, Nat.Ioc_filter_dvd_card_eq_div, Nat.Ioc_filter_dvd_card_eq_div] at hcard
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem nat_real_div_lt_cast_div_add_one (m d : ℕ) (hd : 0 < d) :
    (m : ℝ) / (d : ℝ) < ((m / d : ℕ) : ℝ) + 1 := by
  have hm : m < (m / d + 1) * d := by
    calc
      m = m % d + d * (m / d) := (Nat.mod_add_div m d).symm
      _ < d + d * (m / d) := Nat.add_lt_add_right (Nat.mod_lt m hd) _
      _ = (m / d + 1) * d := by ring
  have hmR : (m : ℝ) < (((m / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast hm
  exact (div_lt_iff₀ (Nat.cast_pos.mpr hd)).mpr hmR
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem interval_multiples_error_lt_one (A B d : ℕ) (hAB : A ≤ B) (hd : 0 < d) :
    |(((Ioc A B).filter (fun n => d ∣ n)).card : ℝ) -
      ((B : ℝ) - (A : ℝ)) / (d : ℝ)| < 1 := by
  rw [interval_multiples_card A B d hAB, Nat.cast_sub (Nat.div_le_div_right hAB), sub_div]
  have hAlo : ((A / d : ℕ) : ℝ) ≤ (A : ℝ) / d := Nat.cast_div_le
  have hBlo : ((B / d : ℕ) : ℝ) ≤ (B : ℝ) / d := Nat.cast_div_le
  have hAhi := nat_real_div_lt_cast_div_add_one A d hd
  have hBhi := nat_real_div_lt_cast_div_add_one B d hd
  apply abs_lt.mpr
  constructor <;> linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem interval_multiples_error_le_one (A B d : ℕ) (hAB : A ≤ B) (hd : 0 < d) :
    |(((Ioc A B).filter (fun n => d ∣ n)).card : ℝ) -
      ((B : ℝ) - (A : ℝ)) / (d : ℝ)| ≤ 1 :=
  (interval_multiples_error_lt_one A B d hAB hd).le
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem mem_small_prime_pool_iff {z : ℝ} (hz : 0 ≤ z) (p : ℕ) :
    p ∈ primeBand 0 z ↔ p.Prime ∧ (p : ℝ) ≤ z := by
  rw [mem_primeBand_iff le_rfl hz]
  constructor
  · exact fun hp => ⟨hp.1, hp.2.2⟩
  · exact fun hp => ⟨hp.1, Nat.cast_pos.mpr hp.1.pos, hp.2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem small_prime_pool_prime {z : ℝ} {p : ℕ} (hp : p ∈ primeBand 0 z) : p.Prime :=
  (mem_filter.mp hp).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem small_prime_pool_le {z : ℝ} (hz : 0 ≤ z) {p : ℕ} (hp : p ∈ primeBand 0 z) :
    (p : ℝ) ≤ z := ((mem_small_prime_pool_iff hz p).mp hp).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem small_prime_avoidance_iff_rough {z : ℝ} {n : ℕ} (hz : 0 ≤ z) (hn : n ≠ 0) :
    (∀ p ∈ primeBand 0 z, ¬p ∣ n) ↔ ∀ p ∈ n.primeFactors, z < (p : ℝ) := by
  constructor
  · intro hav p hp
    by_contra hnot
    exact hav p ((mem_small_prime_pool_iff hz p).mpr
      ⟨Nat.prime_of_mem_primeFactors hp, le_of_not_gt hnot⟩) (Nat.dvd_of_mem_primeFactors hp)
  · intro hrough p hp hdiv
    have hlarge := hrough p (Nat.mem_primeFactors.mpr ⟨small_prime_pool_prime hp, hdiv, hn⟩)
    exact (not_lt_of_ge (small_prime_pool_le hz hp)) hlarge
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem interval_small_prime_avoidance_eq_rough (A B : ℕ) {z : ℝ} (hz : 0 ≤ z) :
    (Ioc A B).filter (fun n : ℕ => ∀ p ∈ primeBand 0 z, ¬p ∣ n) =
      (Ioc A B).filter (fun n : ℕ => ∀ p : ℕ, p ∈ n.primeFactors → z < (p : ℝ)) := by
  classical
  apply filter_congr
  intro n hn
  have hn0 : n ≠ 0 := (lt_of_le_of_lt (Nat.zero_le A) (mem_Ioc.mp hn).1).ne'
  exact small_prime_avoidance_iff_rough hz hn0
end
section
open Finset MeasureTheory
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem theta_eq_log_sum (x : ℝ) :
    Chebyshev.theta x =
      ∑ n ∈ Icc 0 ⌊x⌋₊, if n.Prime then Real.log (n : ℝ) else 0 := by
  rw [Chebyshev.theta_eq_sum_Icc, sum_filter]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem theta_quotient_integrable {z : ℝ} (hz : 1 ≤ z) :
    IntervalIntegrable (fun t => Chebyshev.theta t / t^2) volume 1 z := by
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hz]
  have hg : IntegrableOn (fun t : ℝ => (t^2)⁻¹) (Set.Icc 1 z) := by
    apply ContinuousOn.integrableOn_Icc
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have ht2 : t^2 ≠ 0 := pow_ne_zero 2 ht0
    fun_prop
  have hi := integrableOn_mul_sum_Icc
    (fun n => if n.Prime then Real.log (n : ℝ) else 0) (by norm_num : (0 : ℝ) ≤ 1)
    hg (m := 0)
  simpa only [← theta_eq_log_sum, div_eq_mul_inv, mul_comm] using hi
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_log_reciprocal_sum_eq_abel {z : ℝ} (hz : 1 ≤ z) :
    (∑ p ∈ primeBand 0 z, Real.log (p : ℝ) / p) =
      Chebyshev.theta z / z + ∫ t in (1 : ℝ)..z, Chebyshev.theta t / t^2 := by
  let c : ℕ → ℝ := fun n => if n.Prime then Real.log (n : ℝ) else 0
  have hc (x : ℝ) : (∑ n ∈ Icc 0 ⌊x⌋₊, c n) = Chebyshev.theta x :=
    (theta_eq_log_sum x).symm
  have hd : ∀ t ∈ Set.Icc (1 : ℝ) z, DifferentiableAt ℝ (fun t : ℝ => t⁻¹) t := by
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    fun_prop
  have hi : IntegrableOn (deriv (fun t : ℝ => t⁻¹)) (Set.Icc 1 z) := by
    simp only [deriv_inv']
    apply ContinuousOn.integrableOn_Icc
    intro t ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    have ht2 : t^2 ≠ 0 := pow_ne_zero 2 ht0
    fun_prop
  have hs := sum_mul_eq_sub_sub_integral_mul c (by norm_num : (0 : ℝ) ≤ 1) hz hd hi
  have hl : (∑ n ∈ Ioc ⌊(1 : ℝ)⌋₊ ⌊z⌋₊, (n : ℝ)⁻¹ * c n) =
      ∑ p ∈ primeBand 0 z, Real.log (p : ℝ) / p := by
    have hsets : (Ioc 1 ⌊z⌋₊).filter Nat.Prime = primeBand 0 z := by
      ext p
      simp only [primeBand, Nat.floor_zero, mem_filter, mem_Ioc]
      constructor
      · rintro ⟨⟨hp, hpz⟩, hprime⟩
        exact ⟨⟨by omega, hpz⟩, hprime⟩
      · rintro ⟨⟨_, hpz⟩, hprime⟩
        exact ⟨⟨hprime.one_lt, hpz⟩, hprime⟩
    rw [Nat.floor_one, ← hsets, sum_filter]
    apply sum_congr rfl
    intro p _
    simp only [c, mul_ite, mul_zero, div_eq_mul_inv]
    split_ifs <;> ring
  have he : (fun t : ℝ => deriv (fun t : ℝ => t⁻¹) t *
      ∑ n ∈ Icc 0 ⌊t⌋₊, c n) = (fun t => -(Chebyshev.theta t / t^2)) := by
    funext t
    rw [deriv_inv, hc]
    ring
  rw [hl, hc, hc, Chebyshev.theta_one, mul_zero, sub_zero,
    he, integral_neg, ← intervalIntegral.integral_of_le hz, sub_neg_eq_add] at hs
  simpa only [div_eq_mul_inv, mul_comm] using hs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_log_reciprocal_sum_le {z : ℝ} (hz : 1 ≤ z) :
    (∑ p ∈ primeBand 0 z, Real.log (p : ℝ) / p) ≤
      Real.log 4 * (1 + Real.log z) := by
  have hz0 : 0 < z := zero_lt_one.trans_le hz
  have hlog : IntervalIntegrable (fun t : ℝ => 1 / t) volume 1 z := by
    apply ContinuousOn.intervalIntegrable
    intro t ht
    rw [Set.uIcc_of_le hz] at ht
    have ht0 : t ≠ 0 := by linarith [ht.1]
    fun_prop
  have hib : (∫ t in (1 : ℝ)..z, Chebyshev.theta t / t^2) ≤
      Real.log 4 * Real.log z := by
    calc
      _ ≤ ∫ t in (1 : ℝ)..z, Real.log 4 * (1 / t) := by
        apply intervalIntegral.integral_mono_on hz (theta_quotient_integrable hz)
          (hlog.const_mul _)
        intro t ht
        have ht0 : 0 < t := zero_lt_one.trans_le ht.1
        have htheta := Chebyshev.theta_le_log4_mul_x ht0.le
        calc
          Chebyshev.theta t / t^2 ≤ (Real.log 4 * t) / t^2 :=
            div_le_div_of_nonneg_right htheta (sq_nonneg t)
          _ = Real.log 4 * (1 / t) := by field_simp
      _ = Real.log 4 * Real.log z := by
        rw [intervalIntegral.integral_const_mul]
        congr 1
        simp only [one_div]
        rw [integral_inv (by
          rw [Set.uIcc_of_le hz]
          intro h
          have hbad : (1 : ℝ) ≤ 0 := h.1
          linarith), div_one]
  have he : Chebyshev.theta z / z ≤ Real.log 4 := by
    exact (div_le_iff₀ hz0).mpr (Chebyshev.theta_le_log4_mul_x hz0.le)
  rw [prime_log_reciprocal_sum_eq_abel hz]
  nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_prime_log_reciprocal_sum_le (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {z : ℝ} (hz : 1 ≤ z)
    (hbound : ∀ p ∈ P, (p : ℝ) ≤ z) :
    (∑ p ∈ P, Real.log (p : ℝ) / p) ≤ Real.log 4 * (1 + Real.log z) := by
  apply le_trans _ (prime_log_reciprocal_sum_le hz)
  apply sum_le_sum_of_subset_of_nonneg
  · intro p hp
    exact (mem_primeBand_iff (by norm_num) (by linarith) p).mpr
      ⟨hP p hp, by exact_mod_cast (hP p hp).pos, hbound p hp⟩
  · intro p _ _
    exact div_nonneg (Real.log_natCast_nonneg p) (Nat.cast_nonneg p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem subset_log_moment_bound {ι : Type*} (P : Finset ι) (a w : ι → ℝ)
    (ha : ∀ p ∈ P, 0 ≤ a p) (hw : ∀ p ∈ P, 0 ≤ w p) :
    (∑ S ∈ P.powerset, (∑ p ∈ S, w p) * ∏ p ∈ S, a p) ≤
      (∏ p ∈ P, (1 + a p)) * ∑ p ∈ P, w p * a p := by
  classical
  induction P using Finset.induction_on with
  | empty => simp
  | @insert p P hp ih =>
    have hap := ha p (mem_insert_self _ _)
    have hwp := hw p (mem_insert_self _ _)
    have haP : ∀ r ∈ P, 0 ≤ a r := fun r hr => ha r (mem_insert_of_mem hr)
    have hwP : ∀ r ∈ P, 0 ≤ w r := fun r hr => hw r (mem_insert_of_mem hr)
    have hrec := ih haP hwP
    have hZ : 0 ≤ ∏ r ∈ P, (1 + a r) :=
      prod_nonneg (fun r hr => by linarith [haP r hr])
    have hnew : (∑ S ∈ P.powerset, (∑ r ∈ insert p S, w r) *
        ∏ r ∈ insert p S, a r) =
        a p * (∑ S ∈ P.powerset, (∑ r ∈ S, w r) * ∏ r ∈ S, a r) +
        (w p * a p) * ∏ r ∈ P, (1 + a r) := by
      rw [prod_one_add, mul_sum, mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro S hS
      have hpS : p ∉ S := fun h => hp ((mem_powerset.mp hS) h)
      rw [sum_insert hpS, prod_insert hpS]
      ring
    rw [sum_powerset_insert hp, hnew, prod_insert hp, sum_insert hp]
    have hdiff := mul_nonneg hap (sub_nonneg.mpr hrec)
    have hextra := mul_nonneg (mul_nonneg hap (mul_nonneg hwp hap)) hZ
    nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_reciprocal_mass_le_of_log_moment (T : Finset ℕ)
    (hT : ∀ n ∈ T, 0 < n) {B : ℝ} (hB : 0 < B)
    (hmoment : (∑ n ∈ T, Real.log (n : ℝ) / n) ≤
      B * ∑ n ∈ T, 1 / (n : ℝ)) :
    (∑ n ∈ T, 1 / (n : ℝ)) ≤ 2 + 4 * B := by
  classical
  let F : Finset ℕ := T.filter (fun n : ℕ => (n : ℝ) ≤ Real.exp (2 * B))
  have hF : F ⊆ Icc 1 ⌊Real.exp (2 * B)⌋₊ := by
    intro n hn
    obtain ⟨hnT, hcut⟩ := mem_filter.mp hn
    exact mem_Icc.mpr ⟨hT n hnT, Nat.le_floor hcut⟩
  have hlow : (∑ n ∈ F, 1 / (n : ℝ)) ≤ 1 + 2 * B := by
    calc
      _ ≤ ∑ n ∈ Icc 1 ⌊Real.exp (2 * B)⌋₊, 1 / (n : ℝ) :=
        sum_le_sum_of_subset_of_nonneg hF (fun n _ _ => by positivity)
      _ = (harmonic ⌊Real.exp (2 * B)⌋₊ : ℝ) := by
        simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast,
          one_div]
      _ ≤ 1 + Real.log (Real.exp (2 * B)) :=
        harmonic_floor_le_one_add_log _ (Real.one_le_exp (by linarith))
      _ = 1 + 2 * B := by rw [Real.log_exp]
  have hpoint (n : ℕ) (hn : n ∈ T) :
      (2 * B) * (1 / (n : ℝ)) ≤
        (2 * B) * (if (n : ℝ) ≤ Real.exp (2 * B) then 1 / (n : ℝ) else 0) +
          Real.log (n : ℝ) / n := by
    have hn0 : (0 : ℝ) < n := by exact_mod_cast hT n hn
    split_ifs with hcut
    · linarith [div_nonneg (Real.log_natCast_nonneg n) hn0.le]
    · have hlog : 2 * B ≤ Real.log (n : ℝ) :=
        (Real.le_log_iff_exp_le hn0).mpr (le_of_not_ge hcut)
      simpa only [mul_zero, zero_add, mul_one_div] using
        (div_le_div_of_nonneg_right hlog hn0.le)
  have hsum := sum_le_sum hpoint
  simp only [sum_add_distrib, ← mul_sum, ← sum_filter] at hsum
  change (2 * B) * (∑ n ∈ T, 1 / (n : ℝ)) ≤
    (2 * B) * (∑ n ∈ F, 1 / (n : ℝ)) +
      ∑ n ∈ T, Real.log (n : ℝ) / n at hsum
  have hhalf : (∑ n ∈ T, 1 / (n : ℝ)) ≤ 2 * (∑ n ∈ F, 1 / (n : ℝ)) := by
    nlinarith
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_prime_euler_product_le_of_log_sum (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {B : ℝ} (hB : 0 < B)
    (hlog : (∑ p ∈ P, Real.log (p : ℝ) / p) ≤ B) :
    (∏ p ∈ P, (1 + 1 / (p : ℝ))) ≤ 2 + 4 * B := by
  classical
  let T : Finset ℕ := P.powerset.image (fun S : Finset ℕ => ∏ p ∈ S, p)
  have hinj : Set.InjOn (fun S : Finset ℕ => ∏ p ∈ S, p) P.powerset := by
    intro S hS U hU heq
    have hs : (∏ p ∈ S, p).primeFactors = S := Nat.primeFactors_prod
      (fun p hp => hP p ((mem_powerset.mp hS) hp))
    have hu : (∏ p ∈ U, p).primeFactors = U := Nat.primeFactors_prod
      (fun p hp => hP p ((mem_powerset.mp hU) hp))
    rw [← hs, ← hu]
    exact congrArg Nat.primeFactors heq
  have hpos (S : Finset ℕ) (hS : S ∈ P.powerset) : 0 < ∏ p ∈ S, p :=
    prod_pos (fun p hp => (hP p ((mem_powerset.mp hS) hp)).pos)
  have hT : ∀ n ∈ T, 0 < n := by
    intro n hn
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hn
    exact hpos S hS
  have hprod (S : Finset ℕ) :
      (1 : ℝ) / ((∏ p ∈ S, p : ℕ) : ℝ) = ∏ p ∈ S, 1 / (p : ℝ) := by
    simp only [Nat.cast_prod, one_div, prod_inv_distrib]
  have hmass : (∑ n ∈ T, 1 / (n : ℝ)) = ∏ p ∈ P, (1 + 1 / (p : ℝ)) := by
    change (∑ n ∈ P.powerset.image (fun S => ∏ p ∈ S, p), 1 / (n : ℝ)) = _
    rw [sum_image hinj]
    simp_rw [hprod]
    exact (prod_one_add P).symm
  have hmoment : (∑ n ∈ T, Real.log (n : ℝ) / n) =
      ∑ S ∈ P.powerset, (∑ p ∈ S, Real.log (p : ℝ)) * ∏ p ∈ S, 1 / (p : ℝ) := by
    change (∑ n ∈ P.powerset.image (fun S => ∏ p ∈ S, p), Real.log (n : ℝ) / n) = _
    rw [sum_image hinj]
    apply sum_congr rfl
    intro S hS
    rw [div_eq_mul_inv, ← one_div, hprod]
    congr 1
    rw [Nat.cast_prod, Real.log_prod]
    intro p hp
    exact_mod_cast (hP p ((mem_powerset.mp hS) hp)).ne_zero
  rw [← hmass]
  apply finite_reciprocal_mass_le_of_log_moment T hT hB
  rw [hmoment, hmass]
  calc
    _ ≤ (∏ p ∈ P, (1 + 1 / (p : ℝ))) * ∑ p ∈ P, Real.log (p : ℝ) * (1 / p) :=
      subset_log_moment_bound P (fun p => 1 / (p : ℝ)) (fun p => Real.log (p : ℝ))
        (fun p _ => by positivity) (fun p _ => Real.log_natCast_nonneg p)
    _ ≤ (∏ p ∈ P, (1 + 1 / (p : ℝ))) * B := by
      apply mul_le_mul_of_nonneg_left _ (prod_nonneg (fun p _ => by positivity))
      simpa only [mul_one_div] using hlog
    _ = B * ∏ p ∈ P, (1 + 1 / (p : ℝ)) := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_prime_euler_product_le (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {z : ℝ} (hz : 1 ≤ z)
    (hbound : ∀ p ∈ P, (p : ℝ) ≤ z) :
    (∏ p ∈ P, (1 + 1 / (p : ℝ))) ≤
      2 + 4 * Real.log 4 * (1 + Real.log z) := by
  have hB : 0 < Real.log 4 * (1 + Real.log z) :=
    mul_pos (Real.log_pos (by norm_num)) (by linarith [Real.log_nonneg hz])
  convert finite_prime_euler_product_le_of_log_sum P hP hB
    (finite_prime_log_reciprocal_sum_le P hP hz hbound) using 1
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def primeEulerProductUpperConstant : ℝ :=
  (2 + 4 * Real.log 4) / Real.log 2 + 4 * Real.log 4
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primeEulerProductUpperConstant_pos : 0 < primeEulerProductUpperConstant := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  unfold primeEulerProductUpperConstant
  positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_prime_euler_product_le_log (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {z : ℝ} (hz : 1 ≤ z)
    (hbound : ∀ p ∈ P, (p : ℝ) ≤ z) :
    (∏ p ∈ P, (1 + 1 / (p : ℝ))) ≤
      primeEulerProductUpperConstant * Real.log (2 * z) := by
  apply (finite_prime_euler_product_le P hP hz hbound).trans
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have h4 : 0 < Real.log 4 := Real.log_pos (by norm_num)
  have hzlog : 0 ≤ Real.log z := Real.log_nonneg hz
  have hz0 : z ≠ 0 := ne_of_gt (zero_lt_one.trans_le hz)
  unfold primeEulerProductUpperConstant
  rw [Real.log_mul (by norm_num) hz0]
  have hcancel : ((2 + 4 * Real.log 4) / Real.log 2) * Real.log 2 =
      2 + 4 * Real.log 4 := div_mul_cancel₀ _ h2.ne'
  have hpos : 0 ≤ (2 + 4 * Real.log 4) / Real.log 2 := by positivity
  nlinarith [mul_nonneg hpos hzlog, mul_nonneg h4.le h2.le]
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_probability_gram_diagonal {X : Type*} [Fintype X]
    (μ : X → ℝ) (hmass : ∑ x, μ x = 1) (ψ : X → ℂ)
    (hunit : ∀ x, μ x ≠ 0 → ‖ψ x‖ = 1) :
    (∑ x, (μ x : ℂ) * (starRingEnd ℂ) (ψ x) * ψ x) = 1 := by
  calc
    _ = ∑ x, (μ x : ℂ) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases hx : μ x = 0
      · simp only [hx, Complex.ofReal_zero, zero_mul]
      · rw [mul_assoc, Complex.conj_mul', hunit x hx]
        simp
    _ = 1 := by rw [← Complex.ofReal_sum, hmass, Complex.ofReal_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_measure_frame_reverse_pairing {X I : Type*} [Fintype X] [Fintype I]
    (μ : X → ℝ) (ψ : I → X → ℂ) (k : I) (y : X) :
    (∑ x, (μ x : ℂ) * finiteMeasureFrameKernel ψ x y * (starRingEnd ℂ) (ψ k x)) =
      ∑ i, (∑ x, (μ x : ℂ) * (starRingEnd ℂ) (ψ k x) * ψ i x) * (starRingEnd ℂ) (ψ i y) := by
  unfold finiteMeasureFrameKernel
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro x _
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_probability_frame_reproduction {X I : Type*} [Fintype X] [Fintype I]
    (μ : X → ℝ) (hmass : ∑ x, μ x = 1) (ψ : I → X → ℂ)
    (hunit : ∀ i x, μ x ≠ 0 → ‖ψ i x‖ = 1)
    {ε : ℝ} (hε : 0 ≤ ε)
    (hoff : ∀ i j, i ≠ j →
      ‖∑ x, (μ x : ℂ) * (starRingEnd ℂ) (ψ i x) * ψ j x‖ ≤ ε)
    (k : I) (y : X) (hy : ∀ i, ‖ψ i y‖ ≤ 1) :
    ‖(∑ x, (μ x : ℂ) * finiteMeasureFrameKernel ψ x y * (starRingEnd ℂ) (ψ k x)) -
      (starRingEnd ℂ) (ψ k y)‖ ≤ (Fintype.card I - 1 : ℕ) * ε := by
  rw [finite_measure_frame_reverse_pairing,
    ← Finset.sum_erase_add _ _ (Finset.mem_univ k),
    finite_probability_gram_diagonal μ hmass (ψ k) (hunit k), one_mul, add_sub_cancel_right]
  calc
    _ ≤ ∑ i ∈ Finset.univ.erase k,
        ‖(∑ x, (μ x : ℂ) * (starRingEnd ℂ) (ψ k x) * ψ i x) * (starRingEnd ℂ) (ψ i y)‖ := norm_sum_le _ _
    _ ≤ ∑ _i ∈ Finset.univ.erase k, ε := by
      apply Finset.sum_le_sum
      intro i hi
      rw [norm_mul, Complex.norm_conj]
      simpa only [mul_one] using mul_le_mul (hoff k i (Finset.ne_of_mem_erase hi).symm)
        (hy i) (norm_nonneg _) hε
    _ = _ := by simp
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_family_log_cell_gram (hZ : PrimitiveZeroFreeHalfPlane) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, 0 < Q →
      ∀ {I : Type*} [Fintype I] [DecidableEq I],
      ∀ (P : I → Finset ℕ) (V : I → ℝ) (i : I),
      (∀ j, 0 < V j) → (∀ j p, p ∈ P j → 0 < p) →
      (∀ j, ∑ p ∈ P j, 1 / (p : ℝ) = V j) →
      ∀ a b : ℝ, P i = primeBand a b → 2 ≤ a → 0 ≤ b →
      ∀ h : ℝ, 0 < h → ∀ d : ℤ,
      ∀ t s : BoundedPrimitiveCharacter Q, t ≠ s →
        ‖∑ x : (∀ j, P j),
          if upperLogCell h (Real.log (∏ j, (x j).val : ℕ)) = d then
            (finiteProductWeight (physicalLabelLaw V) x : ℂ) *
              boundedPrimitiveValue t ((∏ j, (x j).val : ℕ) : ZMod (boundedPrimitiveModulus t)) *
              star (boundedPrimitiveValue s ((∏ j, (x j).val : ℕ) : ZMod (boundedPrimitiveModulus s))) else 0‖ ≤
            (C / V i) * a ^ (-(1 : ℝ) / 32) * (1 + Real.log (Q * Q : ℕ) / Real.log a) := by
  obtain ⟨C, hC, hbnd⟩ := prime_tuple_log_cell_correlation_bound hZ
  refine ⟨C, hC, ?_⟩
  intro Q hQ I _ _ P V i hV hp hmass a b hPi ha hb h hh d t s hts
  have hVi := hV i
  have hlog : 0 < Real.log a := Real.log_pos (by linarith)
  have hraw := hbnd (boundedPrimitiveModulus t) (boundedPrimitiveModulus s)
    (bounded_primitive_modulus_pos t) (bounded_primitive_modulus_pos s)
    (boundedPrimitiveValue t) (boundedPrimitiveValue s)
    (bounded_primitive_value_primitive t) (bounded_primitive_value_primitive s)
    (fun he => hts (bounded_primitive_character_injective Q he))
    P V i hV hp hmass a b hPi ha hb h hh d
  have hprod : boundedPrimitiveModulus t * boundedPrimitiveModulus s ≤ Q * Q :=
    Nat.mul_le_mul (bounded_primitive_modulus_le t) (bounded_primitive_modulus_le s)
  have hpos : (0 : ℝ) < (boundedPrimitiveModulus t * boundedPrimitiveModulus s : ℕ) := by
    exact_mod_cast Nat.mul_pos (bounded_primitive_modulus_pos t) (bounded_primitive_modulus_pos s)
  have hl := Real.log_le_log hpos (show ((boundedPrimitiveModulus t * boundedPrimitiveModulus s : ℕ) : ℝ) ≤ (Q * Q : ℕ) by exact_mod_cast hprod)
  apply hraw.trans
  exact mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (div_le_div_of_nonneg_right hl hlog.le)) (by positivity)
end
section
open scoped BigOperators Classical
section
variable
  {I : Type*}
  [sharedInstance1 : Fintype I]
  [sharedInstance2 : DecidableEq I]
  (P : I → Finset ℕ)
  (V : I → ℝ)
include I sharedInstance1 sharedInstance2 P V
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_ideal_kernel_conj  (Q : ℕ) (h : ℝ) (kept : Finset ℤ) (x y : ∀ j, P j) :
    (starRingEnd ℂ) (primeProductIdealKernel P V Q h kept x y) =
      primeProductIdealKernel P V Q h kept y x :=
  finite_cell_kernel_conj _ _ _ _ x y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_ideal_kernel_log_localized  (Q : ℕ) {h : ℝ} (hh : 0 < h)
    (kept : Finset ℤ) (x y : ∀ j, P j) (hne : primeProductIdealKernel P V Q h kept x y ≠ 0) :
    |Real.log (∏ j, (x j).val : ℕ) - Real.log (∏ j, (y j).val : ℕ)| < h := by
  apply upper_log_cell_distance_lt hh
  unfold primeProductIdealKernel finiteCellFrameKernel at hne
  split_ifs at hne with he
  · exact he.1
  · exact (hne rfl).elim
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_ideal_kernel_norm_le  (Q : ℕ) (h : ℝ) (kept : Finset ℤ)
    {ξ : ℝ} (hξ : 0 < ξ)
    (hkept : ∀ d ∈ kept, ξ ≤ finiteCellMass (finiteProductWeight (physicalLabelLaw (P := P) V))
      (fun x => upperLogCell h (Real.log (∏ j, (x j).val : ℕ))) d) (x y : ∀ j, P j) :
    ‖primeProductIdealKernel P V Q h kept x y‖ ≤ (Q * Q : ℕ) / ξ := by
  have hψ (t : BoundedPrimitiveCharacter Q) (z : ∀ j, P j) :
      ‖star (boundedPrimitiveValue t ((∏ j, (z j).val : ℕ) : ZMod (boundedPrimitiveModulus t)))‖ ≤ 1 := by
    rw [norm_star]
    exact (boundedPrimitiveValue t).norm_le_one _
  have hb := finite_cell_kernel_norm_le
    (finiteProductWeight (physicalLabelLaw (P := P) V))
    (fun z => upperLogCell h (Real.log (∏ j, (z j).val : ℕ))) kept _ hψ hξ hkept x y
  exact hb.trans (div_le_div_of_nonneg_right (by exact_mod_cast bounded_primitive_character_card_le Q) hξ.le)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_ideal_kernel_abs_row_le  (hV : ∀ i, 0 ≤ V i) (Q : ℕ) (h : ℝ) (kept : Finset ℤ)
    (hkept : ∀ d ∈ kept, 0 < finiteCellMass (finiteProductWeight (physicalLabelLaw (P := P) V))
      (fun x => upperLogCell h (Real.log (∏ j, (x j).val : ℕ))) d) (x : ∀ j, P j) :
    (∑ y, finiteProductWeight (physicalLabelLaw V) y * ‖primeProductIdealKernel P V Q h kept x y‖) ≤
      (Q * Q : ℕ) := by
  have hμ (z : ∀ j, P j) : 0 ≤ finiteProductWeight (physicalLabelLaw V) z :=
    Finset.prod_nonneg (fun j _ => physical_label_law_nonneg V hV j (z j))
  have hψ (t : BoundedPrimitiveCharacter Q) (z : ∀ j, P j) :
      ‖star (boundedPrimitiveValue t ((∏ j, (z j).val : ℕ) : ZMod (boundedPrimitiveModulus t)))‖ ≤ 1 := by
    rw [norm_star]
    exact (boundedPrimitiveValue t).norm_le_one _
  exact (finite_cell_kernel_abs_row_le _ hμ _ kept hkept _ hψ x).trans
    (by exact_mod_cast bounded_primitive_character_card_le Q)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_ideal_kernel_abs_column_le  (hV : ∀ i, 0 ≤ V i) (Q : ℕ) (h : ℝ) (kept : Finset ℤ)
    (hkept : ∀ d ∈ kept, 0 < finiteCellMass (finiteProductWeight (physicalLabelLaw (P := P) V))
      (fun x => upperLogCell h (Real.log (∏ j, (x j).val : ℕ))) d) (y : ∀ j, P j) :
    (∑ x, finiteProductWeight (physicalLabelLaw V) x * ‖primeProductIdealKernel P V Q h kept x y‖) ≤
      (Q * Q : ℕ) := by
  have hn (x : ∀ j, P j) : ‖primeProductIdealKernel P V Q h kept x y‖ =
      ‖primeProductIdealKernel P V Q h kept y x‖ := by
    rw [← prime_ideal_kernel_conj P V Q h kept y x, Complex.norm_conj]
  simp_rw [hn]
  exact prime_ideal_kernel_abs_row_le P V hV Q h kept hkept y
end
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dirichlet_coprime_nat_bound (α : ℝ) (n : ℕ) (hn : 0 < n) :
    ∃ (u : ℤ) (r : ℕ), 0 < r ∧ r ≤ n ∧ (r : ℤ).gcd u = 1 ∧
      |α - (u : ℝ) / (r : ℝ)| ≤ 1 / (((n : ℝ) + 1) * (r : ℝ)) := by
  obtain ⟨q, hq, hden⟩ := Real.exists_rat_abs_sub_le_and_den_le α hn
  refine ⟨q.num, q.den, q.pos, hden, ?_, ?_⟩
  · simpa only [Int.gcd_def, Int.natAbs_natCast] using q.reduced.symm
  · simpa only [Rat.cast_def] using hq
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dirichlet_coprime_real_bound (α Z S : ℝ)
    (hZ : 0 < Z) (hS : 0 < S) (hscale : 1 ≤ Z / S) :
    ∃ (u : ℤ) (r : ℕ), 0 < r ∧ (r : ℝ) ≤ Z / S ∧ (r : ℤ).gcd u = 1 ∧
      |α - (u : ℝ) / (r : ℝ)| ≤ 1 / (r : ℝ) ^ 2 ∧
      |α - (u : ℝ) / (r : ℝ)| * Z ≤ S / (r : ℝ) := by
  let n : ℕ := ⌊Z / S⌋₊
  have hn : 0 < n := Nat.floor_pos.mpr hscale
  obtain ⟨u, r, hr, hrn, hcop, hβ⟩ := dirichlet_coprime_nat_bound α n hn
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hnR : (0 : ℝ) < n + 1 := by positivity
  have hrnR : (r : ℝ) ≤ n := by exact_mod_cast hrn
  have hnle : (n : ℝ) ≤ Z / S := Nat.floor_le (by positivity)
  have hZle : Z ≤ ((n : ℝ) + 1) * S :=
    (div_le_iff₀ hS).mp (Nat.lt_floor_add_one (Z / S)).le
  refine ⟨u, r, hr, hrnR.trans hnle, hcop, ?_, ?_⟩
  · refine hβ.trans (one_div_le_one_div_of_le (sq_pos_of_pos hrR) ?_)
    nlinarith
  · calc
      _ ≤ (1 / (((n : ℝ) + 1) * (r : ℝ))) * Z :=
        mul_le_mul_of_nonneg_right hβ hZ.le
      _ ≤ (1 / (((n : ℝ) + 1) * (r : ℝ))) * (((n : ℝ) + 1) * S) :=
        mul_le_mul_of_nonneg_left hZle (by positivity)
      _ = S / (r : ℝ) := by field_simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dirichlet_scaled_decomposition (α Z S : ℝ)
    (hZ : 0 < Z) (hS : 0 < S) (hscale : 1 ≤ Z / S) :
    ∃ (u : ℤ) (r : ℕ) (β : ℝ), 0 < r ∧ (r : ℝ) ≤ Z / S ∧
      (r : ℤ).gcd u = 1 ∧ α = (u : ℝ) / (r : ℝ) + β ∧
      |β| ≤ 1 / (r : ℝ) ^ 2 ∧ |β| * Z ≤ S / (r : ℝ) := by
  obtain ⟨u, r, hr, hbudget, hcop, hβ, hscaled⟩ :=
    dirichlet_coprime_real_bound α Z S hZ hS hscale
  exact ⟨u, r, α - (u : ℝ) / (r : ℝ), hr, hbudget, hcop, by ring, hβ, hscaled⟩
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def majorArcMultiplier (ζ β v : ℝ) : ℂ :=
  Complex.exp (Complex.I * (ζ * v + 2 * Real.pi * β * Real.exp v : ℝ))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem real_exp_sub_le_endpoint (v w R : ℝ) (hvw : v ≤ w)
    (hw : Real.exp w ≤ R) : Real.exp w - Real.exp v ≤ R * (w - v) := by
  have ht := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (v - w)) (Real.exp_pos w).le
  rw [← Real.exp_add, show w + (v - w) = v by ring] at ht
  have hR := mul_le_mul_of_nonneg_right hw (sub_nonneg.mpr hvw)
  nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem real_exp_lipschitz_of_endpoint_bounds (v w R : ℝ)
    (hv : Real.exp v ≤ R) (hw : Real.exp w ≤ R) :
    |Real.exp v - Real.exp w| ≤ R * |v - w| := by
  rcases le_total v w with h | h
  · rw [abs_of_nonpos (sub_nonpos.mpr (Real.exp_le_exp.mpr h)),
      abs_of_nonpos (sub_nonpos.mpr h)]
    simpa only [neg_sub] using real_exp_sub_le_endpoint v w R h hw
  · rw [abs_of_nonneg (sub_nonneg.mpr (Real.exp_le_exp.mpr h)),
      abs_of_nonneg (sub_nonneg.mpr h)]
    exact real_exp_sub_le_endpoint w v R h hv
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unit_complex_phase_lipschitz (v w : ℝ) :
    ‖Complex.exp (Complex.I * (v : ℂ)) - Complex.exp (Complex.I * (w : ℂ))‖ ≤ |v - w| := by
  have he : Complex.exp (Complex.I * (v : ℂ)) - Complex.exp (Complex.I * (w : ℂ)) =
      Complex.exp (Complex.I * (w : ℂ)) * (Complex.exp (Complex.I * ((v - w : ℝ) : ℂ)) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  rw [he, norm_mul]
  have hn : ‖Complex.exp (Complex.I * (w : ℂ))‖ = 1 := by
    simpa only [mul_comm] using Complex.norm_exp_ofReal_mul_I w
  rw [hn, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem major_arc_multiplier_norm (ζ β v : ℝ) : ‖majorArcMultiplier ζ β v‖ = 1 := by
  unfold majorArcMultiplier
  simpa only [mul_comm] using
    Complex.norm_exp_ofReal_mul_I (ζ * v + 2 * Real.pi * β * Real.exp v)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem major_arc_multiplier_lipschitz (ζ β v w R : ℝ)
    (hv : Real.exp v ≤ R) (hw : Real.exp w ≤ R) :
    ‖majorArcMultiplier ζ β v - majorArcMultiplier ζ β w‖ ≤
      (|ζ| + 2 * Real.pi * |β| * R) * |v - w| := by
  have hc : 0 ≤ 2 * Real.pi * |β| := by positivity
  have he : (ζ * v + 2 * Real.pi * β * Real.exp v) -
      (ζ * w + 2 * Real.pi * β * Real.exp w) =
      ζ * (v - w) + (2 * Real.pi * β) * (Real.exp v - Real.exp w) := by ring
  calc
    _ ≤ |(ζ * v + 2 * Real.pi * β * Real.exp v) -
        (ζ * w + 2 * Real.pi * β * Real.exp w)| :=
      unit_complex_phase_lipschitz _ _
    _ ≤ |ζ * (v - w)| + |(2 * Real.pi * β) * (Real.exp v - Real.exp w)| := by
      rw [he]
      exact abs_add_le _ _
    _ = |ζ| * |v - w| + (2 * Real.pi * |β|) * |Real.exp v - Real.exp w| := by
      simp only [abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (show (0 : ℝ) < 2 by norm_num)]
    _ ≤ |ζ| * |v - w| + (2 * Real.pi * |β|) * (R * |v - w|) :=
      (add_le_add_right) (mul_le_mul_of_nonneg_left (real_exp_lipschitz_of_endpoint_bounds v w R hv hw) hc) _
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem major_arc_multiplier_two_coordinates (ζ β a b a' b' R h : ℝ)
    (ha : |a - a'| ≤ h) (hb : |b - b'| ≤ h)
    (hab : Real.exp (a + b) ≤ R) (hab' : Real.exp (a' + b') ≤ R) :
    ‖majorArcMultiplier ζ β (a + b) - majorArcMultiplier ζ β (a' + b')‖ ≤
      2 * h * (|ζ| + 2 * Real.pi * |β| * R) := by
  have hR : 0 ≤ R := (Real.exp_pos (a + b)).le.trans hab
  have hC : 0 ≤ |ζ| + 2 * Real.pi * |β| * R := by positivity
  have hdiff : |(a + b) - (a' + b')| ≤ 2 * h := by
    calc
      _ = |(a - a') + (b - b')| := by congr 1; ring
      _ ≤ |a - a'| + |b - b'| := abs_add_le _ _
      _ ≤ 2 * h := by linarith
  calc
    _ ≤ (|ζ| + 2 * Real.pi * |β| * R) * |(a + b) - (a' + b')| :=
      major_arc_multiplier_lipschitz ζ β _ _ R hab hab'
    _ ≤ (|ζ| + 2 * Real.pi * |β| * R) * (2 * h) :=
      mul_le_mul_of_nonneg_left hdiff hC
    _ = _ := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem major_arc_multiplier_log_products (ζ β x y x' y' R h : ℝ)
    (hx : 0 < x) (hy : 0 < y) (hx' : 0 < x') (hy' : 0 < y')
    (hlogx : |Real.log x - Real.log x'| ≤ h)
    (hlogy : |Real.log y - Real.log y'| ≤ h)
    (hxy : x * y ≤ R) (hxy' : x' * y' ≤ R) :
    ‖majorArcMultiplier ζ β (Real.log (x * y)) -
        majorArcMultiplier ζ β (Real.log (x' * y'))‖ ≤
      2 * h * (|ζ| + 2 * Real.pi * |β| * R) := by
  rw [Real.log_mul hx.ne' hy.ne', Real.log_mul hx'.ne' hy'.ne']
  apply major_arc_multiplier_two_coordinates ζ β _ _ _ _ R h hlogx hlogy
  · simpa only [Real.exp_add, Real.exp_log hx, Real.exp_log hy] using hxy
  · simpa only [Real.exp_add, Real.exp_log hx', Real.exp_log hy'] using hxy'
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fin_tensor_row_events_at (N : ℕ) {S T : Fin N → Type*}
    (row : (g : Fin N) → (T g → ℂ) → S g → ℂ) (s : (g : Fin N) → S g)
    (E : Fin N → Type*) [∀ g, Fintype (E g)]
    (target : (g : Fin N) → E g → T g) (weight : (g : Fin N) → E g → ℂ)
    (hrow : ∀ g F, row g F (s g) = ∑ e : E g, weight g e * F (target g e))
    (F : ((g : Fin N) → T g) → ℂ) :
    finTensorRow N row F s =
      ∑ e : (g : Fin N) → E g, (∏ g, weight g (e g)) * F (fun g => target g (e g)) := by
  classical
  have he := fin_tensor_row_intertwines_on N
    (S := fun _ => Unit) (T := T)
    (fun g G _ => ∑ e : E g, weight g e * G (target g e)) row
    (fun g _ => s g) (fun _ t => t) (fun _ _ => True) (fun _ _ => True)
    (by
      intro g u _ G K hGK
      have hh : G = K := funext (fun t => hGK t trivial)
      rw [hh]
      exact (hrow g K).symm)
    F F (fun _ _ => rfl) (fun _ => ()) (fun _ => trivial)
  rw [← he]
  exact fin_tensor_row_events N (fun g (_ : Unit) => E g)
    (fun g _ => target g) (fun g _ => weight g) F (fun _ => ())
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteOccupiedCells {X D : Type*} [Fintype X] [DecidableEq D]
    (cell : X → D) : Finset D := Finset.univ.image cell
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteRetainedCells {X D : Type*} [Fintype X] [DecidableEq D]
    (μ : X → ℝ) (cell : X → D) (ξ : ℝ) : Finset D :=
  (finiteOccupiedCells cell).filter (fun d => ξ ≤ finiteCellMass μ cell d)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_cell_mem_occupied {X D : Type*} [Fintype X] [DecidableEq D]
    (cell : X → D) (x : X) : cell x ∈ finiteOccupiedCells cell := by
  exact Finset.mem_image.mpr ⟨x, Finset.mem_univ x, rfl⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_retained_cell_mass {X D : Type*} [Fintype X] [DecidableEq D]
    (μ : X → ℝ) (cell : X → D) (ξ : ℝ) {d : D}
    (hd : d ∈ finiteRetainedCells μ cell ξ) : ξ ≤ finiteCellMass μ cell d :=
  (Finset.mem_filter.mp hd).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_cell_not_retained_iff {X D : Type*} [Fintype X] [DecidableEq D]
    (μ : X → ℝ) (cell : X → D) (ξ : ℝ) (x : X) :
    cell x ∉ finiteRetainedCells μ cell ξ ↔ finiteCellMass μ cell (cell x) < ξ := by
  simp only [finiteRetainedCells, Finset.mem_filter, finite_cell_mem_occupied, true_and, not_le]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_cell_mass_partition {X D : Type*} [Fintype X] [DecidableEq D]
    (μ : X → ℝ) (cell : X → D) (S : Finset D) :
    (∑ d ∈ S, finiteCellMass μ cell d) = ∑ x, if cell x ∈ S then μ x else 0 := by
  unfold finiteCellMass
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hx : cell x ∈ S
  · rw [if_pos hx, Finset.sum_eq_single (cell x)]
    · simp
    · intro d _ hd
      simp [Ne.symm hd]
    · exact fun h => (h hx).elim
  · rw [if_neg hx]
    apply Finset.sum_eq_zero
    intro d hd
    have he : cell x ≠ d := by intro he; exact hx (he ▸ hd)
    simp [he]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_discarded_cell_mass_identity {X D : Type*} [Fintype X] [DecidableEq D]
    (μ : X → ℝ) (cell : X → D) (ξ : ℝ) :
    (∑ x, if cell x ∉ finiteRetainedCells μ cell ξ then μ x else 0) =
      ∑ d ∈ (finiteOccupiedCells cell).filter (fun d => finiteCellMass μ cell d < ξ),
        finiteCellMass μ cell d := by
  rw [finite_cell_mass_partition]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Finset.mem_filter, finite_cell_mem_occupied, true_and,
    finite_cell_not_retained_iff]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_discarded_cell_mass_le {X D : Type*} [Fintype X] [DecidableEq D]
    (μ : X → ℝ) (cell : X → D) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    (∑ x, if cell x ∉ finiteRetainedCells μ cell ξ then μ x else 0) ≤
      (finiteOccupiedCells cell).card * ξ := by
  rw [finite_discarded_cell_mass_identity]
  calc
    _ ≤ ∑ _d ∈ (finiteOccupiedCells cell).filter (fun d => finiteCellMass μ cell d < ξ), ξ := by
      apply Finset.sum_le_sum
      intro d hd
      exact (Finset.mem_filter.mp hd).2.le
    _ = (((finiteOccupiedCells cell).filter (fun d => finiteCellMass μ cell d < ξ)).card : ℝ) * ξ := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast Finset.card_filter_le _ _) hξ
end
section
open Finset Filter
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primeFactors_card_le_multiplicity (n : ℕ) :
    n.primeFactors.card ≤ primeFactorMultiplicity n := by
  calc
    _ = ∑ _p ∈ n.primeFactors, (1 : ℕ) := by simp
    _ ≤ ∑ p ∈ n.primeFactors, n.factorization p := by
      apply sum_le_sum
      intro p hp
      apply Nat.one_le_iff_ne_zero.mpr
      exact Finsupp.mem_support_iff.mp (by simpa only [Nat.support_factorization] using hp)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_factor_inverse_sum_le_card {n : ℕ} {Y : ℝ} (hY : 1 < Y)
    (hlarge : ∀ p ∈ n.primeFactors, Y ≤ (p : ℝ)) :
    (∑ p ∈ n.primeFactors, 1 / ((p : ℝ) - 1)) ≤
      (n.primeFactors.card : ℝ) / (Y - 1) := by
  calc
    _ ≤ ∑ _p ∈ n.primeFactors, 1 / (Y - 1) := by
      apply sum_le_sum
      intro p hp
      exact one_div_le_one_div_of_le (by linarith) (by linarith [hlarge p hp])
    _ = _ := by simp [div_eq_mul_inv]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_factor_inverse_sum_le_log {n : ℕ} (hn : n ≠ 0)
    {Y : ℝ} (hY : 1 < Y) (hlarge : ∀ p ∈ n.primeFactors, Y ≤ (p : ℝ)) :
    (∑ p ∈ n.primeFactors, 1 / ((p : ℝ) - 1)) ≤
      Real.log (n : ℝ) / (Real.log Y * (Y - 1)) := by
  have hcard : (n.primeFactors.card : ℝ) ≤ (primeFactorMultiplicity n : ℝ) :=
    Nat.cast_le.mpr (primeFactors_card_le_multiplicity n)
  calc
    _ ≤ (n.primeFactors.card : ℝ) / (Y - 1) :=
      prime_factor_inverse_sum_le_card hY hlarge
    _ ≤ (primeFactorMultiplicity n : ℝ) / (Y - 1) :=
      div_le_div_of_nonneg_right hcard (by linarith)
    _ ≤ (Real.log (n : ℝ) / Real.log Y) / (Y - 1) :=
      div_le_div_of_nonneg_right
        (multiplicity_le_log_div_of_large_primeFactors hn hY hlarge) (by linarith)
    _ = _ := by rw [div_div]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_factor_inverse_sum_le_four_rpow {L : ℝ}
    (hL : 2 ≤ L) (hlog16 : Real.log 16 ≤ L) (hlogL : 1 ≤ Real.log L)
    {n : ℕ} (hn : n ≠ 0) (hsize : (n : ℝ) ≤ 16 * Real.exp L)
    (hlarge : ∀ p ∈ n.primeFactors, L^20 ≤ (p : ℝ)) :
    (∑ p ∈ n.primeFactors, 1 / ((p : ℝ) - 1)) ≤ 4 * L^(-19 : ℝ) := by
  have hL0 : 0 < L := by linarith
  have hpow : (2 : ℝ) ≤ L^20 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hL 20
    norm_num at hh
    linarith
  have hY : 1 < L^20 := by linarith
  have hlogY : 1 ≤ Real.log (L^20) := by
    rw [Real.log_pow]
    norm_num
    linarith
  have hden : L^20 / 2 ≤ Real.log (L^20) * (L^20 - 1) := by
    have hmul := mul_le_mul_of_nonneg_right hlogY (by linarith : 0 ≤ L^20 - 1)
    nlinarith
  have hn0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hnum : Real.log (n : ℝ) ≤ 2 * L := by
    have hh := Real.log_le_log hn0 hsize
    rw [Real.log_mul (by norm_num) (Real.exp_ne_zero L), Real.log_exp] at hh
    linarith
  calc
    _ ≤ Real.log (n : ℝ) / (Real.log (L^20) * (L^20 - 1)) :=
      prime_factor_inverse_sum_le_log hn hY hlarge
    _ ≤ (2 * L) / (L^20 / 2) :=
      div_le_div₀ (by positivity) hnum (by positivity) hden
    _ = 4 * L^(-19 : ℝ) := by
      rw [Real.rpow_neg hL0.le]
      norm_num
      field_simp
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_prime_factor_inverse_sum_le_four_rpow :
    ∀ᶠ L : ℝ in atTop, ∀ n : ℕ, n ≠ 0 → (n : ℝ) ≤ 16 * Real.exp L →
      (∀ p ∈ n.primeFactors, L^20 ≤ (p : ℝ)) →
      (∑ p ∈ n.primeFactors, 1 / ((p : ℝ) - 1)) ≤ 4 * L^(-19 : ℝ) := by
  filter_upwards [eventually_ge_atTop (2 : ℝ), eventually_ge_atTop (Real.log 16),
    Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))]
    with L hL hlog16 hlogL
  exact fun n hn hsize hlarge =>
    prime_factor_inverse_sum_le_four_rpow hL hlog16 hlogL hn hsize hlarge
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem totient_sieve_prime_product (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    Nat.totient (∏ p ∈ P, p) = ∏ p ∈ P, (p - 1) := by
  have hp0 : (∏ p ∈ P, p) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun p hp => (hP p hp).ne_zero)
  rw [Nat.totient_eq_div_primeFactors_mul, Nat.primeFactors_prod hP,
    Nat.div_self (Nat.pos_of_ne_zero hp0), one_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem totient_sieve_prime_product_reciprocal (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    1 / (Nat.totient (∏ p ∈ P, p) : ℝ) = ∏ p ∈ P, (1 / ((p : ℝ) - 1)) := by
  rw [totient_sieve_prime_product P hP, Nat.cast_prod]
  simp only [one_div, prod_inv_distrib]
  congr 1
  apply prod_congr rfl
  intro p hp
  rw [Nat.cast_sub (hP p hp).one_le, Nat.cast_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem totient_sieve_prime_product_divisors (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    (∏ p ∈ P, p).divisors = P.powerset.image (fun S => ∏ p ∈ S, p) := by
  have hp0 : (∏ p ∈ P, p) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun p hp => (hP p hp).ne_zero)
  have hsq : Squarefree (∏ p ∈ P, p) := by
    refine squarefree_prod_of_pairwise_isCoprime (fun p hp q hq hpq => ?_)
      (fun p hp => (hP p hp).squarefree)
    simp only [← Nat.coprime_iff_isRelPrime]
    exact (Nat.coprime_primes (hP p hp) (hP q hq)).mpr hpq
  ext d
  constructor
  · intro hd
    have hdvd := Nat.dvd_of_mem_divisors hd
    refine mem_image.mpr ⟨d.primeFactors, mem_powerset.mpr ?_,
      Nat.prod_primeFactors_of_squarefree (hsq.squarefree_of_dvd hdvd)⟩
    simpa only [Nat.primeFactors_prod hP] using Nat.primeFactors_mono hdvd hp0
  · intro hd
    obtain ⟨S, hS, rfl⟩ := mem_image.mp hd
    exact Nat.mem_divisors.mpr
      ⟨prod_dvd_prod_of_subset S P (fun p => p) (mem_powerset.mp hS), hp0⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem totient_sieve_sum_divisors_eq_subsets (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (F : ℕ → ℝ) :
    (∑ d ∈ (∏ p ∈ P, p).divisors, F d) =
      ∑ S ∈ P.powerset, F (∏ p ∈ S, p) := by
  rw [totient_sieve_prime_product_divisors P hP]
  apply sum_image
  intro S hS T hT heq
  have hs : (∏ p ∈ S, p).primeFactors = S := Nat.primeFactors_prod
    (fun p hp => hP p ((mem_powerset.mp hS) hp))
  have ht : (∏ p ∈ T, p).primeFactors = T := Nat.primeFactors_prod
    (fun p hp => hP p ((mem_powerset.mp hT) hp))
  rw [← hs, ← ht]
  exact congrArg Nat.primeFactors heq
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem totient_sieve_divisor_mass (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) :
    (∑ d ∈ (∏ p ∈ P, p).divisors, 1 / (Nat.totient d : ℝ)) =
      ∏ p ∈ P, (1 + 1 / ((p : ℝ) - 1)) := by
  rw [totient_sieve_sum_divisors_eq_subsets P hP]
  calc
    _ = ∑ S ∈ P.powerset, ∏ p ∈ S, 1 / ((p : ℝ) - 1) := by
      apply sum_congr rfl
      intro S hS
      exact totient_sieve_prime_product_reciprocal S
        (fun p hp => hP p ((mem_powerset.mp hS) hp))
    _ = _ := (prod_one_add P).symm
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem totient_sieve_marked_subset_sum (P : Finset ℕ) (w : ℕ → ℝ)
    {p : ℕ} (hp : p ∈ P) :
    (∑ S ∈ P.powerset, if p ∈ S then ∏ q ∈ S, w q else 0) =
      w p * ∏ q ∈ P.erase p, (1 + w q) := by
  classical
  have hn : ∀ S ∈ (P.erase p).powerset, p ∉ S := by
    intro S hS
    exact notMem_mono (mem_powerset.mp hS) (notMem_erase p P)
  calc
    _ = (∑ S ∈ (P.erase p).powerset, if p ∈ S then ∏ q ∈ S, w q else 0) +
        ∑ S ∈ (P.erase p).powerset,
          if p ∈ insert p S then ∏ q ∈ insert p S, w q else 0 := by
      conv_lhs => rw [← insert_erase hp]
      exact sum_powerset_insert (notMem_erase p P) _
    _ = 0 + ∑ S ∈ (P.erase p).powerset, w p * ∏ q ∈ S, w q := by
      congr 1
      · exact sum_eq_zero (fun S hS => if_neg (hn S hS))
      · apply sum_congr rfl
        intro S hS
        rw [if_pos (mem_insert_self _ _), prod_insert (hn S hS)]
    _ = _ := by rw [zero_add, ← mul_sum, ← prod_one_add]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem totient_sieve_subset_union_bound (P : Finset ℕ) (w : ℕ → ℝ)
    (hw : ∀ p ∈ P, 0 ≤ w p) (bad : ℕ → Prop) [DecidablePred bad] :
    (∑ S ∈ P.powerset.filter (fun S => ∃ p ∈ S, bad p), ∏ p ∈ S, w p) ≤
      (∑ p ∈ P.filter bad, w p) * ∏ p ∈ P, (1 + w p) := by
  classical
  have hprod : ∀ S ∈ P.powerset, 0 ≤ ∏ p ∈ S, w p := by
    intro S hS
    exact prod_nonneg (fun p hp => hw p ((mem_powerset.mp hS) hp))
  calc
    _ = ∑ S ∈ P.powerset, if ∃ p ∈ S, bad p then ∏ p ∈ S, w p else 0 :=
      sum_filter _ _
    _ ≤ ∑ S ∈ P.powerset, ∑ p ∈ P.filter bad,
        if p ∈ S then ∏ q ∈ S, w q else 0 := by
      apply sum_le_sum
      intro S hS
      by_cases hb : ∃ p ∈ S, bad p
      · rw [if_pos hb]
        obtain ⟨p, hpS, hpb⟩ := hb
        have hpP : p ∈ P.filter bad := mem_filter.mpr ⟨(mem_powerset.mp hS) hpS, hpb⟩
        have hsingle := single_le_sum
          (f := fun p => if p ∈ S then ∏ q ∈ S, w q else 0)
          (fun q _ => by split_ifs <;> first | exact hprod S hS | positivity) hpP
        simpa only [if_pos hpS] using hsingle
      · rw [if_neg hb]
        apply sum_nonneg
        intro p _
        split_ifs <;> first | exact hprod S hS | positivity
    _ = ∑ p ∈ P.filter bad,
        ∑ S ∈ P.powerset, if p ∈ S then ∏ q ∈ S, w q else 0 := sum_comm
    _ = ∑ p ∈ P.filter bad, w p * ∏ q ∈ P.erase p, (1 + w q) := by
      apply sum_congr rfl
      intro p hp
      exact totient_sieve_marked_subset_sum P w (mem_filter.mp hp).1
    _ ≤ ∑ p ∈ P.filter bad, w p * ∏ q ∈ P, (1 + w q) := by
      apply sum_le_sum
      intro p hp
      apply mul_le_mul_of_nonneg_left _ (hw p (mem_filter.mp hp).1)
      apply prod_le_prod_of_subset_of_one_le₀ (erase_subset p P)
      · intro q hq
        linarith [hw q (mem_of_mem_erase hq)]
      · intro q hq _
        linarith [hw q hq]
    _ = _ := (sum_mul _ _ _).symm
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem totient_sieve_principal_error_eq_bad_mass {Ω : Type*} (T : Finset Ω)
    (μ : Ω → ℝ) (value : Ω → ℕ) (hμ : ∀ u ∈ T, 0 ≤ μ u) (d : ℕ) :
    |(∑ u ∈ T.filter (fun u => Nat.Coprime d (value u)), μ u) / (Nat.totient d : ℝ) -
        (∑ u ∈ T, μ u) / (Nat.totient d : ℝ)| =
      (∑ u ∈ T.filter (fun u => ¬ Nat.Coprime d (value u)), μ u) /
        (Nat.totient d : ℝ) := by
  have hsplit := sum_filter_add_sum_filter_not T
    (fun u => Nat.Coprime d (value u)) μ
  have hbad : 0 ≤ ∑ u ∈ T.filter (fun u => ¬ Nat.Coprime d (value u)), μ u :=
    sum_nonneg (fun u hu => hμ u (mem_filter.mp hu).1)
  rw [← hsplit, add_div]
  have hdiv : 0 ≤ (∑ u ∈ T.filter (fun u => ¬ Nat.Coprime d (value u)), μ u) /
      (Nat.totient d : ℝ) := div_nonneg hbad (Nat.cast_nonneg _)
  rw [show (∑ u ∈ T.filter (fun u => Nat.Coprime d (value u)), μ u) /
      (Nat.totient d : ℝ) -
        ((∑ u ∈ T.filter (fun u => Nat.Coprime d (value u)), μ u) /
          (Nat.totient d : ℝ) +
          (∑ u ∈ T.filter (fun u => ¬ Nat.Coprime d (value u)), μ u) /
            (Nat.totient d : ℝ)) =
      -((∑ u ∈ T.filter (fun u => ¬ Nat.Coprime d (value u)), μ u) /
        (Nat.totient d : ℝ)) by ring, abs_neg, abs_of_nonneg hdiv]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem totient_sieve_principal_replacement_identity {Ω : Type*}
    (T : Finset Ω) (M : Finset ℕ) (μ : Ω → ℝ) (value : Ω → ℕ)
    (hμ : ∀ u ∈ T, 0 ≤ μ u) :
    (∑ d ∈ M,
      |(∑ u ∈ T.filter (fun u => Nat.Coprime d (value u)), μ u) /
          (Nat.totient d : ℝ) - (∑ u ∈ T, μ u) / (Nat.totient d : ℝ)|) =
      ∑ u ∈ T, μ u *
        ∑ d ∈ M.filter (fun d => ¬ Nat.Coprime d (value u)), 1 / (Nat.totient d : ℝ) := by
  calc
    _ = ∑ d ∈ M,
        (∑ u ∈ T.filter (fun u => ¬ Nat.Coprime d (value u)), μ u) /
          (Nat.totient d : ℝ) := by
      apply sum_congr rfl
      intro d _
      exact totient_sieve_principal_error_eq_bad_mass T μ value hμ d
    _ = ∑ d ∈ M, ∑ u ∈ T,
        μ u * (if ¬ Nat.Coprime d (value u) then 1 / (Nat.totient d : ℝ) else 0) := by
      apply sum_congr rfl
      intro d _
      rw [sum_div, sum_filter]
      apply sum_congr rfl
      intro u _
      split_ifs <;> simp [div_eq_mul_inv]
    _ = ∑ u ∈ T, ∑ d ∈ M,
        μ u * (if ¬ Nat.Coprime d (value u) then 1 / (Nat.totient d : ℝ) else 0) :=
      sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro u _
      rw [← mul_sum, sum_filter]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem totient_sieve_principal_replacement_bound {Ω : Type*}
    (T : Finset Ω) (M : Finset ℕ) (μ : Ω → ℝ) (value : Ω → ℕ)
    (hμ : ∀ u ∈ T, 0 ≤ μ u) (X B : ℝ) (hX : (∑ u ∈ T, μ u) = X)
    (hpoint : ∀ u ∈ T, μ u ≠ 0 →
      (∑ d ∈ M.filter (fun d => ¬ Nat.Coprime d (value u)), 1 / (Nat.totient d : ℝ)) ≤ B) :
    (∑ d ∈ M,
      |(∑ u ∈ T.filter (fun u => Nat.Coprime d (value u)), μ u) /
          (Nat.totient d : ℝ) - X / (Nat.totient d : ℝ)|) ≤ X * B := by
  rw [← hX, totient_sieve_principal_replacement_identity T M μ value hμ, sum_mul]
  apply sum_le_sum
  intro u hu
  by_cases hz : μ u = 0
  · simp only [hz, zero_mul, le_refl]
  · exact mul_le_mul_of_nonneg_left (hpoint u hu hz) (hμ u hu)
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finitePairEventMass {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : X → ℝ) (ν : Y → ℝ) (E : X → Y → Prop) : ℝ :=
  ∑ x, ∑ y, if E x y then μ x * ν y else 0
section
variable
  {X Y : Type*}
  [sharedInstance1 : Fintype X]
  [sharedInstance2 : Fintype Y]
  (μ : X → ℝ)
  (ν : Y → ℝ)
  (hμ : ∀ x, 0 ≤ μ x)
  (hν : ∀ y, 0 ≤ ν y)
  (E : X → Y → Prop)
include X Y sharedInstance1 sharedInstance2 μ ν hμ hν E
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_pair_event_mass_nonneg  : 0 ≤ finitePairEventMass μ ν E := by
  apply Finset.sum_nonneg
  intro x _
  apply Finset.sum_nonneg
  intro y _
  split_ifs
  · exact mul_nonneg (hμ x) (hν y)
  · exact le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_pair_event_pairing_sq_le  (K : X → Y → ℂ) (hK : ∀ x y, ‖K x y‖ ≤ 1)
    (f : X → ℂ) (g : Y → ℂ) :
    ‖∑ x, ∑ y, if E x y then
      ((μ x * ν y : ℝ) : ℂ) * (K x y * f x * g y) else 0‖ ^ 2 ≤
      finitePairEventMass μ ν E *
        ((∑ x, μ x * ‖f x‖ ^ 2) * ∑ y, ν y * ‖g y‖ ^ 2) := by
  let w (z : X × Y) : ℝ := if E z.1 z.2 then μ z.1 * ν z.2 else 0
  let F (z : X × Y) : ℂ := K z.1 z.2 * f z.1 * g z.2
  have hw (z : X × Y) : 0 ≤ w z := by
    dsimp only [w]
    split_ifs
    · exact mul_nonneg (hμ z.1) (hν z.2)
    · exact le_rfl
  have hmass : (∑ z, w z) = finitePairEventMass μ ν E := by
    rw [Fintype.sum_prod_type]
    rfl
  have hleft : (∑ z, (w z : ℂ) * F z) = ∑ x, ∑ y, if E x y then
      ((μ x * ν y : ℝ) : ℂ) * (K x y * f x * g y) else 0 := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro x _
    apply Finset.sum_congr rfl
    intro y _
    by_cases he : E x y <;> simp [w, F, he]
  have hnorm (x : X) (y : Y) :
      ‖K x y * f x * g y‖ ^ 2 ≤ ‖f x‖ ^ 2 * ‖g y‖ ^ 2 := by
    have hk : ‖K x y‖ ^ 2 ≤ 1 := by nlinarith [hK x y, norm_nonneg (K x y)]
    calc
      _ = ‖K x y‖ ^ 2 * (‖f x‖ ^ 2 * ‖g y‖ ^ 2) := by rw [norm_mul, norm_mul]; ring
      _ ≤ 1 * (‖f x‖ ^ 2 * ‖g y‖ ^ 2) :=
        mul_le_mul_of_nonneg_right hk (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = _ := one_mul _
  have henergy : (∑ z, w z * ‖F z‖ ^ 2) ≤
      (∑ x, μ x * ‖f x‖ ^ 2) * ∑ y, ν y * ‖g y‖ ^ 2 := by
    calc
      _ ≤ ∑ z : X × Y, μ z.1 * ν z.2 * (‖f z.1‖ ^ 2 * ‖g z.2‖ ^ 2) := by
        apply Finset.sum_le_sum
        intro z _
        dsimp only [w, F]
        split_ifs
        · exact mul_le_mul_of_nonneg_left (hnorm z.1 z.2) (mul_nonneg (hμ z.1) (hν z.2))
        · simp only [zero_mul]
          exact mul_nonneg (mul_nonneg (hμ z.1) (hν z.2)) (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = _ := by
        rw [Fintype.sum_prod_type, Finset.sum_mul_sum]
        apply Finset.sum_congr rfl
        intro x _
        apply Finset.sum_congr rfl
        intro y _
        ring
  have hc := finite_weighted_sum_cauchy Finset.univ w (fun z _ => hw z) F
  rw [hleft, hmass] at hc
  exact hc.trans (mul_le_mul_of_nonneg_left henergy (finite_pair_event_mass_nonneg μ ν hμ hν E))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_pair_event_pairing_le  (K : X → Y → ℂ) (hK : ∀ x y, ‖K x y‖ ≤ 1)
    (f : X → ℂ) (g : Y → ℂ) :
    ‖∑ x, ∑ y, if E x y then
      ((μ x * ν y : ℝ) : ℂ) * (K x y * f x * g y) else 0‖ ≤
      Real.sqrt (finitePairEventMass μ ν E) *
        Real.sqrt ((∑ x, μ x * ‖f x‖ ^ 2) * ∑ y, ν y * ‖g y‖ ^ 2) := by
  have hc := finite_pair_event_pairing_sq_le μ ν hμ hν E K hK f g
  have hm := finite_pair_event_mass_nonneg μ ν hμ hν E
  have hE : 0 ≤ (∑ x, μ x * ‖f x‖ ^ 2) * ∑ y, ν y * ‖g y‖ ^ 2 := by
    exact mul_nonneg (Finset.sum_nonneg (fun x _ => mul_nonneg (hμ x) (sq_nonneg _)))
      (Finset.sum_nonneg (fun y _ => mul_nonneg (hν y) (sq_nonneg _)))
  have hs := Real.sqrt_le_sqrt hc
  rw [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul hm] at hs
  exact hs
end
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_subsets_complement {I M : Type*} [Fintype I] [DecidableEq I]
    [AddCommMonoid M] (Z : Finset I) (F : Finset I → M) :
    (∑ T ∈ Z.powerset, F T) =
      ∑ S : Finset I, if univ \ S ⊆ Z then F (univ \ S) else 0 := by
  classical
  have he : (∑ T ∈ Z.powerset, F T) = ∑ T : Finset I, if T ⊆ Z then F T else 0 := by
    rw [← sum_filter]
    congr 1
    ext T
    simp only [mem_powerset, mem_filter, mem_univ, true_and]
  rw [he]
  let e : Finset I ≃ Finset I :=
    ⟨fun T => Tᶜ, fun T => Tᶜ, compl_compl, compl_compl⟩
  exact (e.sum_comp (fun T => if T ⊆ Z then F T else 0)).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_ghost_old_event_sum {P : Type*} (n : P → ℕ)
    {N : ℕ} (old : Fin N → UnrestrictedResidueParticle n)
    (η ρ : ℝ) (F : Finset (Fin N) → ℂ) :
    (∑ T ∈ (globalBirthVisitZeroIndices (fun _ => 0) old).powerset,
      (((-η / ρ) ^ T.card * ((1 - η) / ρ ^ 2) ^
        (globalBirthVisitZeroIndices (fun _ => 0) old \ T).card : ℝ) : ℂ) * F (univ \ T)) =
    ∑ S : Finset (Fin N),
      (((∏ j ∈ S, physicalGhostRetention n (1 - η) ρ (old j)) *
        ∏ j ∈ univ \ S, physicalGhostTermination n (1 - η) ρ (old j) : ℝ) : ℂ) * F S := by
  classical
  rw [sum_subsets_complement]
  apply sum_congr rfl
  intro S _
  have hc : univ \ (univ \ S) = S := by
    ext j
    simp only [mem_sdiff, mem_univ, true_and, not_not]
  by_cases hS : univ \ S ⊆ globalBirthVisitZeroIndices (fun _ => 0) old
  · rw [if_pos hS, hc]
    have hw := physical_ghost_old_event_coefficient n old η ρ (univ \ S) hS
    rw [hc] at hw
    rw [← hw]
  · rw [if_neg hS, physical_ghost_terminated_coefficient_zero n old η ρ (univ \ S) hS,
      mul_zero, Complex.ofReal_zero, zero_mul]
end
section
open Finset Classical
section
variable {G : Type*} {P : G → Type*}
  (n : ∀ g, P g → ℕ) {M : G → ℕ}
  (S : ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : SharedActiveLabels P S → Type*) (Δ D : ∀ c, A c → G → ℤ)
  (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
  (e : FullActiveEdgeEvent n S B A Δ D x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fullActiveEdgeEventTarget_shared :
    (productActiveMemorySplit S B (fullActiveEdgeEventTarget n S B A Δ D x e)).1 =
      (productActiveMemorySplit S B x).1 := by
  simp only [fullActiveEdgeEventTarget, Equiv.apply_symm_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fullActiveEdgeEventTarget_total [Fintype G] :
    productTotalMemory (fullActiveEdgeEventTarget n S B A Δ D x e) =
      productTotalMemory (unrestrictedJointEventTarget n
        (Δ (productActiveMemorySplit S B x).1 e.1) (D (productActiveMemorySplit S B x).1 e.1)
        (fun g => (S g)ᶜ.card) B (productActiveMemorySplit S B x).2 e.2) := by
  exact productActiveMemorySplit_total_memory_symm S B _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fullActiveEdgeEventWeight_full_caps [Fintype G]
    (ω : ∀ c, A c → ℝ) (μ : ∀ g, P g → ℝ) (ρ : ℝ) (V : G → ℝ) :
    fullActiveEdgeEventWeight n S B A Δ D ω μ ρ V x e =
      if productTotalMemory x ≤ B ∧ productTotalMemory (fullActiveEdgeEventTarget n S B A Δ D x e) ≤ B
      then ω (productActiveMemorySplit S B x).1 e.1 *
        ∏ g, unrestrictedBoundedEventWeight (n g)
          (Δ (productActiveMemorySplit S B x).1 e.1 g) (D (productActiveMemorySplit S B x).1 e.1 g)
          (μ g) ρ (V g) (S g)ᶜ.card B ((productActiveMemorySplit S B x).2 g) (e.2 g)
      else 0 := by
  rw [fullActiveEdgeEventTarget_total]
  unfold fullActiveEdgeEventWeight unrestrictedJointCutoffEventWeight
  rw [productActiveMemorySplit_total_memory]
  split_ifs <;> simp only [mul_zero]
end
end
section
open Finset Classical
universe uJ uK uG uP uA
section
variable {J : Type uJ} {K : Type uK} {G : Type uG} {P : G → Type uP}
  (n : ∀ g, P g → ℕ) {M : G → ℕ}
  (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type uA)
  (Δ D : ∀ k c, A k c → G → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def FullMixedMemoryEvent : (J ⊕ K) →
    ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B → Type _
  | .inl _, s => ULift.{uA} (CoupledGhostEvent M B s)
  | .inr k, s => FullActiveEdgeEvent n (S k) B (A k) (Δ k) (D k) s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable abbrev fullMixedMemoryEventFintype [Fintype G] [∀ g, Fintype (P g)]
    [∀ g p, NeZero (n g p)] [∀ k c, Fintype (A k c)] (k : J ⊕ K)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) :
    Fintype (FullMixedMemoryEvent n S B A Δ D k s) := by
  cases k <;> dsimp [FullMixedMemoryEvent] <;> infer_instance
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedMemoryEventTarget (k : J ⊕ K)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) :
    FullMixedMemoryEvent n S B A Δ D k s →
      ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B :=
  match k with
  | .inl _ => fun e => coupledGhostJointEventTarget M B s e.down
  | .inr k => fullActiveEdgeEventTarget n (S k) B (A k) (Δ k) (D k) s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullMixedMemoryEventWeight [Fintype G]
    (ω : ∀ k c, A k c → ℝ) (μ : ∀ g, P g → ℝ) (q : J → ℝ) (ρ : ℝ) (V : G → ℝ)
    (k : J ⊕ K)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) :
    FullMixedMemoryEvent n S B A Δ D k s → ℝ :=
  match k with
  | .inl j => fun e => coupledGhostJointEventWeight
      (fun g => physicalGhostRetention (n g) (q j) ρ)
      (fun g => physicalGhostTermination (n g) (q j) ρ)
      (fun g => physicalGhostBirth (n g) (q j) ρ (V g))
      (fun g => unrestrictedResidueWeight (μ g)) M B s e.down
  | .inr k => fullActiveEdgeEventWeight n (S k) B (A k) (Δ k) (D k) (ω k) μ ρ V s
end
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_projected_probe_tensor_energy {G : Type*} [Fintype G] [DecidableEq G]
    {I X : G → Type*} [∀ g, Fintype (I g)] [∀ g, DecidableEq (I g)] [∀ g, Fintype (X g)]
    (μ : ∀ g, X g → ℝ) (hμ : ∀ g x, 0 ≤ μ g x) (hmass : ∀ g, ∑ x, μ g x = 1)
    (A B : ∀ g, Finset (I g)) (hAB : ∀ g, Disjoint (A g) (B g)) (hm : ∀ g, 0 < (A g).card)
    (s : Finset G) (f : (∀ g, I g → X g) → ℂ) :
    finiteWeightedEnergy (finiteProductWeight (fun g => finiteProductWeight (fun _ : I g => μ g)))
      (finiteCoordinateFinsetAction (fun g v => finiteCoordinateComponent (fun _ : I g => μ g)
        (A g) (A g ∪ B g).toList (finiteSlotSymmetrize v)) s f) ≤
      (∏ g ∈ s, (((B g).card : ℝ) ^ (B g).card / ((A g).card : ℝ) ^ (B g).card)) *
        finiteWeightedEnergy (finiteProductWeight (fun g => finiteProductWeight (fun _ : I g => μ g))) f := by
  apply finite_coordinate_finset_energy_le
    (fun g => finiteProductWeight (fun _ : I g => μ g))
    (fun g x => Finset.prod_nonneg (fun i _ => hμ g (x i)))
    (fun g v => finiteCoordinateComponent (fun _ : I g => μ g)
      (A g) (A g ∪ B g).toList (finiteSlotSymmetrize v))
    (fun g => (((B g).card : ℝ) ^ (B g).card / ((A g).card : ℝ) ^ (B g).card))
    (fun _ => by positivity)
  intro g v
  exact finite_projected_probe_energy (μ g) (hμ g) (hmass g) (A g) (B g) (hAB g) (hm g) v
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def finiteGroupSlotSymmetric {G : Type*} [DecidableEq G] {I X : G → Type*}
    (g : G) (f : (∀ h, I h → X h) → ℂ) : Prop :=
  ∀ (σ : Equiv.Perm (I g)) x,
    f (Function.update x g (finiteSlotRelabel σ (x g))) = f x
section
variable
  {G : Type*}
  [sharedInstance1 : DecidableEq G]
  {I X : G → Type*}
include G sharedInstance1 I X
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_group_section_symmetric
    (g : G) (f : (∀ h, I h → X h) → ℂ) (hf : finiteGroupSlotSymmetric g f)
    (x : ∀ h, I h → X h) (σ : Equiv.Perm (I g)) :
    finiteSlotPermute σ (fun y => f (Function.update x g y)) = fun y => f (Function.update x g y) := by
  funext y
  have h := hf σ (Function.update x g y)
  simpa only [Function.update_self, Function.update_idem, finiteSlotPermute] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_group_symmetrized_lift_eq
    [∀ g, Fintype (I g)] [∀ g, DecidableEq (I g)]
    (g : G) (P : ((I g → X g) → ℂ) → (I g → X g) → ℂ)
    (f : (∀ h, I h → X h) → ℂ) (hf : finiteGroupSlotSymmetric g f) :
    finiteCoordinateLift g (fun v => P (finiteSlotSymmetrize v)) f = finiteCoordinateLift g P f := by
  funext x
  rw [finite_coordinate_lift_eq_update, finite_coordinate_lift_eq_update,
    finite_slot_symmetrize_eq_self _ (finite_group_section_symmetric g f hf x)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_group_compose_preserves_symmetry  (g : G)
    (P : ∀ h, ((I h → X h) → ℂ) → (I h → X h) → ℂ)
    (is : List G) (hg : g ∉ is) (f : (∀ h, I h → X h) → ℂ)
    (hf : finiteGroupSlotSymmetric g f) :
    finiteGroupSlotSymmetric g (finiteCoordinateCompose P is f) := by
  intro σ x
  exact finite_coordinate_compose_preserves_invariance g (finiteSlotRelabel σ) P is hg f (hf σ) x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_group_symmetrized_compose_eq  [∀ g, Fintype (I g)] [∀ g, DecidableEq (I g)]
    (P : ∀ h, ((I h → X h) → ℂ) → (I h → X h) → ℂ)
    (is : List G) (hnodup : is.Nodup) (f : (∀ h, I h → X h) → ℂ)
    (hf : ∀ g, finiteGroupSlotSymmetric g f) :
    finiteCoordinateCompose (fun g v => P g (finiteSlotSymmetrize v)) is f =
      finiteCoordinateCompose P is f := by
  induction is with
  | nil => rfl
  | cons g is ih =>
    obtain ⟨hg, ht⟩ := List.nodup_cons.mp hnodup
    simp only [finiteCoordinateCompose, ih ht]
    exact finite_group_symmetrized_lift_eq g (P g) _
      (finite_group_compose_preserves_symmetry g P is hg f (hf g))
end
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullActivePermutationWeight {G : Type*} [Fintype G] [DecidableEq G]
    (M : G → ℕ) (_τ : FullActiveSlotPermutations M) : ℝ :=
  (Fintype.card (FullActiveSlotPermutations M) : ℝ)⁻¹
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fullActivePermutationWeight_nonneg {G : Type*} [Fintype G] [DecidableEq G]
    (M : G → ℕ) (τ : FullActiveSlotPermutations M) : 0 ≤ fullActivePermutationWeight M τ :=
  inv_nonneg.mpr (Nat.cast_nonneg _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fullActivePermutationWeight_mass {G : Type*} [Fintype G] [DecidableEq G]
    (M : G → ℕ) : ∑ τ, fullActivePermutationWeight M τ = 1 := by
  have hc : (Fintype.card (FullActiveSlotPermutations M) : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  simp only [fullActivePermutationWeight, sum_const, card_univ, nsmul_eq_mul]
  exact mul_inv_cancel₀ hc
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def fullActiveAverage {G : Type*} [Fintype G] [DecidableEq G]
    {P Z : G → Type*} {M : G → ℕ} {B : ℕ}
    (f : ProductBoundedOrderedState P Z M B → ℂ)
    (x : ProductBoundedOrderedState P Z M B) : ℂ :=
  ∑ τ : FullActiveSlotPermutations M, (fullActivePermutationWeight M τ : ℂ) *
    f (fullActivePermutation τ x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fullActiveAverage_symmetric {G : Type*} [Fintype G] [DecidableEq G]
    {P Z : G → Type*} {M : G → ℕ} {B : ℕ}
    (f : ProductBoundedOrderedState P Z M B → ℂ) (hf : ProductMemorySymmetric f) :
    ProductMemorySymmetric (fullActiveAverage f) := by
  intro x g σ
  unfold fullActiveAverage
  apply sum_congr rfl
  intro τ _
  exact congrArg (fun z : ℂ => (fullActivePermutationWeight M τ : ℂ) * z)
    (fullActivePermutation_symmetric τ f hf x g σ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fullActiveAverage_energy_le {G : Type*} [Fintype G] [DecidableEq G]
    {P Z : G → Type*} [∀ g, Fintype (P g)] [∀ g, Fintype (Z g)]
    {M : G → ℕ} {B : ℕ} (μ : ∀ g, P g → ℝ) (ν : ∀ g, Z g → ℝ)
    (hμ : ∀ g p, 0 ≤ μ g p) (hν : ∀ g z, 0 ≤ ν g z)
    (f : ProductBoundedOrderedState P Z M B → ℂ) :
    finiteWeightedEnergy (productMemoryWeight μ ν) (fullActiveAverage f) ≤
      finiteWeightedEnergy (productMemoryWeight μ ν) f := by
  calc
    _ ≤ ∑ τ, fullActivePermutationWeight M τ *
        finiteWeightedEnergy (productMemoryWeight μ ν) (fun x => f (fullActivePermutation τ x)) :=
      finite_subprobability_average_energy_le (fullActivePermutationWeight M) (productMemoryWeight μ ν)
        (fullActivePermutationWeight_nonneg M) (fullActivePermutationWeight_mass M).le
        (productMemoryWeight_nonneg μ ν hμ hν) (fun τ x => f (fullActivePermutation τ x))
    _ = _ := by
      simp_rw [fullActivePermutation_energy μ ν]
      rw [← sum_mul, fullActivePermutationWeight_mass, one_mul]
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_residue_eligible_subset_raw_hit {P : Type*} {N : ℕ}
    (n : P → ℕ) (Δ D : ℤ) (old : Fin N → UnrestrictedResidueParticle n) :
    unrestrictedResidueEligible n Δ D old ⊆
      globalBirthRawHitIndices (fun p => (Δ : ZMod (n p))) ⟨N, old⟩ := by
  intro j hj
  exact (global_birth_raw_hit_indices_mem (fun p => (Δ : ZMod (n p))) ⟨N, old⟩ j).mpr
    ((mem_unrestrictedResidueEligible n Δ D old j).mp hj).1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_edge_raw_row_eq_residue_action {P : Type*}
    [Fintype P] [DecidableEq P] {t N : ℕ}
    (n : P → ℕ) (Δ D : ℤ) (source target : Fin t ↪ P)
    (hsource : ∀ i, ¬ (n (source i) : ℤ) ∣ D)
    (htarget : ∀ i, ¬ (n (target i) : ℤ) ∣ D)
    (H : Finset P) (old : Fin N → UnrestrictedResidueParticle n)
    (β : P → ℝ) (ρ V : ℝ) (B : ℕ)
    (F : Finset P → FiniteOrderedTuple (UnrestrictedResidueParticle n) → ℂ) :
    globalBirthEdgeRawRow source target (fun p => (Δ : ZMod (n p))) H old
      (globalBirthRawHitIndices (fun p => (Δ : ZMod (n p))) ⟨N, old⟩) β ρ V B F =
    unrestrictedResidueEdgeAction n Δ D source old (fun p => β p / V) ρ V B
      (fun _stores promotions e fresh =>
        if unrestrictedEdgeTarget old Sigma.fst promotions e fresh = target ∧
          (∀ s, fresh s ∉ H) then 1 else 0)
      (fun target' q => F (H ∪ univ.image target') q) := by
  let small := unrestrictedResidueEligible n Δ D old
  let large := globalBirthRawHitIndices (fun p => (Δ : ZMod (n p))) ⟨N, old⟩
  have hsub : small ⊆ large := unrestricted_residue_eligible_subset_raw_hit n Δ D old
  let phase := fun (_stores promotions : Finset (Fin t))
      (e : promotions ↪ large) (fresh : UnrestrictedFreshLabels P promotions) =>
    if unrestrictedEdgeTarget old Sigma.fst promotions e fresh = target ∧
      (∀ s, fresh s ∉ H) then (1 : ℂ) else 0
  have hz : ∀ stores promotions e fresh,
      (∃ i, (e i).val ∉ small) → phase stores promotions e fresh = 0 := by
    intro stores promotions e fresh he
    obtain ⟨i, hi⟩ := he
    have hn : ¬ (unrestrictedEdgeTarget old Sigma.fst promotions e fresh = target ∧
        (∀ s, fresh s ∉ H)) := by
      intro hv
      apply hi
      apply (mem_unrestrictedResidueEligible n Δ D old _).mpr
      refine ⟨(global_birth_raw_hit_indices_mem _ _ _).mp (e i).property, ?_⟩
      have hlabel : (old (e i).val).1 = target i.val := by
        rw [← hv.1]
        exact (unrestrictedTargetLabels_promoted promotions
          (fun j => (old (e j).val).1) fresh i).symm
      rw [hlabel]
      exact htarget i.val
    exact if_neg hn
  have he := unrestricted_edge_action_restrict_eligibility source old Sigma.fst
    (unrestrictedResidueSeed n) (unrestrictedResidueTransport n Δ)
    unrestrictedResidueHit (fun p => β p / V) ρ V small large hsub B phase hz
    (fun target' q => F (H ∪ univ.image target') q)
  have hs (stores : Finset (Fin t)) :
      unrestrictedResidueStorageAllowed n D source stores := fun i _ => hsource i
  unfold unrestrictedResidueEdgeAction
  simp only [hs, if_true]
  exact he.symm
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def intervalDivisibilityRemainder (A B d : ℕ) : ℝ :=
  (((Ioc A B).filter (fun n => d ∣ n)).card : ℝ) - ((B : ℝ) - (A : ℝ)) / (d : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_subset_product_dvd_iff (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime) (n : ℕ) :
    (∏ p ∈ S, p) ∣ n ↔ ∀ p ∈ S, p ∣ n := by
  constructor
  · intro hn p hp
    exact (dvd_prod_of_mem (fun p : ℕ => p) hp).trans hn
  · intro hn
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p S hp ih =>
      rw [prod_insert hp]
      have hpPrime := hS p (mem_insert_self _ _)
      have hSPrime : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
      have hcop : p.Coprime (∏ q ∈ S, q) := by
        apply Nat.Coprime.prod_right
        intro q hq
        exact (Nat.coprime_primes hpPrime (hSPrime q hq)).mpr
          (fun heq => hp (heq ▸ hq))
      exact hcop.mul_dvd_of_dvd_of_dvd (hn p (mem_insert_self _ _))
        (ih hSPrime (fun q hq => hn q (mem_insert_of_mem hq)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem interval_prime_intersection_moment (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (A B : ℕ) (S : Finset ℕ) (hS : S ⊆ P) :
    (∑ _n ∈ (Ioc A B).filter (fun n => ∀ p ∈ S, p ∣ n), (1 : ℝ)) =
      ((B : ℝ) - (A : ℝ)) * (∏ p ∈ S, 1 / (p : ℝ)) +
        intervalDivisibilityRemainder A B (∏ p ∈ S, p) := by
  have hfilter : (Ioc A B).filter (fun n => ∀ p ∈ S, p ∣ n) =
      (Ioc A B).filter (fun n => (∏ p ∈ S, p) ∣ n) := by
    apply filter_congr
    intro n _
    exact (prime_subset_product_dvd_iff S (fun p hp => hP p (hS hp)) n).symm
  have hrecip : (∏ p ∈ S, 1 / (p : ℝ)) = 1 / ((∏ p ∈ S, p : ℕ) : ℝ) := by
    simp only [one_div, prod_inv_distrib, Nat.cast_prod]
  rw [hfilter, hrecip]
  simp only [sum_const, nsmul_eq_mul, mul_one, intervalDivisibilityRemainder]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem interval_divisibility_remainder_abs_le_one (A B d : ℕ)
    (hAB : A ≤ B) (hd : 0 < d) : |intervalDivisibilityRemainder A B d| ≤ 1 :=
  interval_multiples_error_le_one A B d hAB hd
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem interval_divisibility_remainder_sum_le (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (A B : ℕ) (hAB : A ≤ B) (D : ℝ) (hD : 0 ≤ D) :
    (∑ d ∈ blockSieveModuli P D, |intervalDivisibilityRemainder A B d|) ≤ D := by
  calc
    _ ≤ ∑ _d ∈ blockSieveModuli P D, (1 : ℝ) := by
      apply sum_le_sum
      intro d hd
      exact interval_divisibility_remainder_abs_le_one A B d hAB
        (block_sieve_modulus_properties P hP D hd).1
    _ = ((blockSieveModuli P D).card : ℝ) := by simp
    _ ≤ ((Icc 1 ⌊D⌋₊).card : ℝ) := by
      exact_mod_cast card_le_card (filter_subset (fun d => d ∣ ∏ p ∈ P, p) (Icc 1 ⌊D⌋₊))
    _ = (⌊D⌋₊ : ℝ) := by simp
    _ ≤ D := Nat.floor_le hD
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_reciprocal_prime_sieve_events :
    ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type*} (P : Finset ℕ) (T : Finset Ω) (μ : Ω → ℝ)
        (bad : Ω → ℕ → Prop) [∀ t p, Decidable (bad t p)] (r : ℕ → ℝ)
        {z X : ℝ} {h : ℕ},
        1 < z → 0 ≤ X → 1 ≤ h → Even h →
        (∀ p ∈ P, p.Prime) → (∀ p ∈ P, (p : ℝ) ≤ z) →
        (∀ t ∈ T, 0 ≤ μ t) →
        (∀ S ∈ P.powerset,
          (∑ t ∈ T.filter (fun t => ∀ p ∈ S, bad t p), μ t) =
            X * (∏ p ∈ S, 1 / (p : ℝ)) + r (∏ p ∈ S, p)) →
        |(∑ t ∈ T.filter (fun t => ∀ p ∈ P, ¬bad t p), μ t) -
            X * (∏ p ∈ P, (1 - 1 / (p : ℝ)))| ≤
          X * (∏ p ∈ P, (1 - 1 / (p : ℝ))) * K * Real.exp (-(h : ℝ)) +
            ∑ d ∈ blockSieveModuli P (z^(4 * (h : ℝ) + 2)), |r d| := by
  obtain ⟨C, hC, hshell⟩ := exists_finite_prime_reciprocal_shell_bound
  refine ⟨blockSieveModelErrorConstant C (1/2),
    block_sieve_model_error_constant_pos C (1/2), ?_⟩
  intro Ω P T μ bad decBad r z X h hz hX hh heven hP hPz hμ hmoment
  have hg : ∀ p ∈ P, 0 ≤ 1 / (p : ℝ) ∧ 1 / (p : ℝ) ≤ 1 - (1/2 : ℝ) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hP p hp).two_le
    refine ⟨by positivity, ?_⟩
    have hb := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hp2
    norm_num at hb ⊢
    exact hb
  exact finite_prime_sieve_events P T μ bad (fun p => 1 / (p : ℝ)) r
    hz hX hC (by norm_num) hh heven hP hPz hμ hg (hshell P hP) hmoment
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_predecessor_reciprocal_le_twice {p : ℕ} (hp : p.Prime) :
    1 / ((p : ℝ) - 1) ≤ 2 / (p : ℝ) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  apply (div_le_div_iff₀ (by linarith) (by linarith)).mpr
  nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_prime_predecessor_reciprocal_shell_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ P : Finset ℕ, (∀ p ∈ P, p.Prime) →
      ∀ w : ℝ, 1 < w →
        (∑ p ∈ P.filter (fun p : ℕ => w < (p : ℝ) ∧ (p : ℝ) ≤ w^2),
          1 / ((p : ℝ) - 1)) ≤ C := by
  obtain ⟨C, hC, hbound⟩ := exists_finite_prime_reciprocal_shell_bound
  refine ⟨2*C, by positivity, ?_⟩
  intro P hP w hw
  calc
    _ ≤ ∑ p ∈ P.filter (fun p : ℕ => w < (p : ℝ) ∧ (p : ℝ) ≤ w^2),
        2 / (p : ℝ) := by
      apply sum_le_sum
      intro p hp
      exact prime_predecessor_reciprocal_le_twice (hP p (mem_filter.mp hp).1)
    _ = 2 * (∑ p ∈ P.filter (fun p : ℕ => w < (p : ℝ) ∧ (p : ℝ) ≤ w^2),
        1 / (p : ℝ)) := by rw [mul_sum]; congr 1; ext p; ring
    _ ≤ 2*C := mul_le_mul_of_nonneg_left (hbound P hP w hw) (by norm_num)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_odd_prime_reciprocal_sieve_events :
    ∃ K : ℝ, 0 < K ∧
      ∀ {Ω : Type*} (P : Finset ℕ) (T : Finset Ω) (μ : Ω → ℝ)
        (bad : Ω → ℕ → Prop) [∀ t p, Decidable (bad t p)] (r : ℕ → ℝ)
        {z X : ℝ} {h : ℕ},
        1 < z → 0 ≤ X → 1 ≤ h → Even h →
        (∀ p ∈ P, p.Prime) → (∀ p ∈ P, p ≠ 2) →
        (∀ p ∈ P, (p : ℝ) ≤ z) → (∀ t ∈ T, 0 ≤ μ t) →
        (∀ S ∈ P.powerset,
          (∑ t ∈ T.filter (fun t => ∀ p ∈ S, bad t p), μ t) =
            X * (∏ p ∈ S, 1 / ((p : ℝ) - 1)) + r (∏ p ∈ S, p)) →
        |(∑ t ∈ T.filter (fun t => ∀ p ∈ P, ¬bad t p), μ t) -
            X * (∏ p ∈ P, (1 - 1 / ((p : ℝ) - 1)))| ≤
          X * (∏ p ∈ P, (1 - 1 / ((p : ℝ) - 1))) * K * Real.exp (-(h : ℝ)) +
            ∑ d ∈ blockSieveModuli P (z^(4 * (h : ℝ) + 2)), |r d| := by
  obtain ⟨C, hC, hshell⟩ := exists_prime_predecessor_reciprocal_shell_bound
  refine ⟨blockSieveModelErrorConstant C (1/2),
    block_sieve_model_error_constant_pos C (1/2), ?_⟩
  intro Ω P T μ bad decBad r z X h hz hX hh heven hP hodd hPz hμ hmoment
  have hg : ∀ p ∈ P,
      0 ≤ 1 / ((p : ℝ) - 1) ∧ 1 / ((p : ℝ) - 1) ≤ 1 - (1/2 : ℝ) := by
    intro p hp
    have hp3 : 3 ≤ p := by have := (hP p hp).two_le; have := hodd p hp; omega
    have hp3R : (3 : ℝ) ≤ p := by exact_mod_cast hp3
    have hden : (2 : ℝ) ≤ (p : ℝ) - 1 := by linarith
    refine ⟨by positivity, ?_⟩
    have hb := one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2) hden
    norm_num at hb ⊢
    exact hb
  exact finite_prime_sieve_events P T μ bad (fun p => 1 / ((p : ℝ) - 1)) r
    hz hX hC (by norm_num) hh heven hP hPz hμ hg (hshell P hP) hmoment
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem odd_small_prime_avoidance_iff_rough {z : ℝ} {n : ℕ}
    (hz : 0 ≤ z) (hodd : ¬2 ∣ n) :
    (∀ p ∈ (primeBand 0 z).erase 2, ¬p ∣ n) ↔
      ∀ p ∈ n.primeFactors, z < (p : ℝ) := by
  have hn : n ≠ 0 := by intro hn; subst n; exact hodd (dvd_zero 2)
  rw [← small_prime_avoidance_iff_rough hz hn]
  constructor
  · intro hav p hp
    by_cases hp2 : p = 2
    · simpa only [hp2] using hodd
    · exact hav p (mem_erase.mpr ⟨hp2, hp⟩)
  · intro hav p hp
    exact hav p (mem_of_mem_erase hp)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem not_two_dvd_two_mul_add_one (u : ℕ) : ¬2 ∣ 2*u + 1 := by omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem two_mul_add_one_odd_prime_avoidance_iff_rough (u : ℕ) {z : ℝ}
    (hz : 0 ≤ z) :
    (∀ p ∈ (primeBand 0 z).erase 2, ¬p ∣ 2*u + 1) ↔
      ∀ p ∈ (2*u + 1).primeFactors, z < (p : ℝ) :=
  odd_small_prime_avoidance_iff_rough hz (not_two_dvd_two_mul_add_one u)
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_cell_reverse_pairing {X D I : Type*} [Fintype X] [Fintype I]
    [DecidableEq D] (μ : X → ℝ) (cell : X → D) (kept : Finset D)
    (ψ : I → X → ℂ) (k : I) (y : X) (hy : cell y ∈ kept) :
    (∑ x, (μ x : ℂ) * finiteCellFrameKernel μ cell kept ψ x y * (starRingEnd ℂ) (ψ k x)) =
      ∑ x, (finiteCellLaw μ cell (cell y) x : ℂ) * finiteMeasureFrameKernel ψ x y *
        (starRingEnd ℂ) (ψ k x) := by
  apply Finset.sum_congr rfl
  intro x _
  by_cases hxy : cell x = cell y
  · simp only [finiteCellFrameKernel, hxy, hy, and_self, if_true,
      finiteCellLaw]
    push_cast
    ring
  · simp only [finiteCellFrameKernel, hxy, false_and, if_false,
      finiteCellLaw, Complex.ofReal_zero, zero_mul, mul_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_cell_character_reproduction {X D I : Type*} [Fintype X] [Fintype I]
    [DecidableEq D] (μ : X → ℝ) (cell : X → D) (kept : Finset D)
    (ψ : I → X → ℂ) (hunit : ∀ i x, μ x ≠ 0 → ‖ψ i x‖ = 1)
    {δ ξ : ℝ} (hδ : 0 ≤ δ) (hξ : 0 < ξ)
    (hkept : ∀ d ∈ kept, ξ ≤ finiteCellMass μ cell d)
    (hraw : ∀ d ∈ kept, ∀ i j, i ≠ j →
      ‖∑ x, if cell x = d then (μ x : ℂ) * (starRingEnd ℂ) (ψ i x) * ψ j x else 0‖ ≤ δ)
    (k : I) (y : X) (hy : cell y ∈ kept) (hψy : ∀ i, ‖ψ i y‖ ≤ 1) :
    ‖(∑ x, (μ x : ℂ) * finiteCellFrameKernel μ cell kept ψ x y * (starRingEnd ℂ) (ψ k x)) -
      (starRingEnd ℂ) (ψ k y)‖ ≤ (Fintype.card I - 1 : ℕ) * (δ / ξ) := by
  rw [finite_cell_reverse_pairing μ cell kept ψ k y hy]
  refine finite_probability_frame_reproduction (finiteCellLaw μ cell (cell y))
    (finite_cell_law_mass μ cell (cell y) (ne_of_gt (hξ.trans_le (hkept _ hy)))) ψ ?_
    (div_nonneg hδ hξ.le) ?_ k y hψy
  · intro i x hx
    apply hunit i x
    intro hzero
    apply hx
    simp only [finiteCellLaw, hzero, zero_div, ite_self]
  · intro i j hij
    exact finite_cell_gram_norm_le μ cell (cell y) ψ i j hδ hξ (hkept _ hy) (hraw _ hy i j hij)
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem upper_log_cell_monotone {h : ℝ} (hh : 0 < h) : Monotone (upperLogCell h) := by
  intro x y hxy
  exact Int.ceil_mono (div_le_div_of_nonneg_right hxy hh.le)
section
variable
  {X : Type*}
  [sharedInstance1 : Fintype X]
  (z : X → ℝ)
  {h a b : ℝ}
  (hh : 0 < h)
include X sharedInstance1 z h a b hh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem upper_log_occupied_cells_subset
    (hz : ∀ x, a ≤ z x ∧ z x ≤ b) :
    finiteOccupiedCells (fun x => upperLogCell h (z x)) ⊆
      Finset.Icc (upperLogCell h a) (upperLogCell h b) := by
  intro d hd
  obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hd
  exact Finset.mem_Icc.mpr ⟨upper_log_cell_monotone hh (hz x).1,
    upper_log_cell_monotone hh (hz x).2⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem upper_log_occupied_cells_card_le
    (hz : ∀ x, a ≤ z x ∧ z x ≤ b) :
    (finiteOccupiedCells (fun x => upperLogCell h (z x))).card ≤
      (upperLogCell h b - upperLogCell h a + 1).toNat := by
  have hc := Finset.card_le_card (upper_log_occupied_cells_subset z hh hz)
  rw [Int.card_Icc] at hc
  have he : upperLogCell h b - upperLogCell h a + 1 =
      upperLogCell h b + 1 - upperLogCell h a := by ring
  simpa only [he] using hc
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem upper_log_occupied_cells_card_real_le  (hab : a ≤ b)
    (hz : ∀ x, a ≤ z x ∧ z x ≤ b) :
    ((finiteOccupiedCells (fun x => upperLogCell h (z x))).card : ℝ) ≤
      (b - a) / h + 2 := by
  have hle := upper_log_cell_monotone hh hab
  have hnonneg : 0 ≤ upperLogCell h b - upperLogCell h a + 1 := by omega
  have hc : ((finiteOccupiedCells (fun x => upperLogCell h (z x))).card : ℝ) ≤
      ((upperLogCell h b : ℤ) : ℝ) - ((upperLogCell h a : ℤ) : ℝ) + 1 := by
    have hc := upper_log_occupied_cells_card_le z hh hz
    have hcZ : ((finiteOccupiedCells (fun x => upperLogCell h (z x))).card : ℤ) ≤
        ((upperLogCell h b - upperLogCell h a + 1).toNat : ℤ) := by exact_mod_cast hc
    rw [Int.toNat_of_nonneg hnonneg] at hcZ
    exact_mod_cast hcZ
  have hu := Int.ceil_lt_add_one (b / h)
  have hl := Int.le_ceil (a / h)
  change (upperLogCell h b : ℝ) < b / h + 1 at hu
  change a / h ≤ (upperLogCell h a : ℝ) at hl
  rw [sub_div]
  linarith
end
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem euler_correction_interval_product (N : ℕ) :
    (∏ n ∈ Icc 2 (N + 1), (1 + 1 / ((n : ℝ)^2 - 1))) =
      2 * ((N : ℝ) + 1) / ((N : ℝ) + 2) := by
  induction N with
  | zero => norm_num
  | succ N ih =>
    rw [show N.succ + 1 = (N + 1) + 1 by omega,
      prod_Icc_succ_top (by omega : 2 ≤ (N + 1) + 1), ih]
    push_cast
    have h1 : (N : ℝ) + 2 ≠ 0 := by positivity
    have h2 : (N : ℝ) + 1 + 2 ≠ 0 := by positivity
    have h3 : ((N : ℝ) + 1 + 1)^2 - 1 ≠ 0 := by
      have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      nlinarith
    field_simp
    ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem euler_correction_product_le_two (P : Finset ℕ)
    (hP : ∀ p ∈ P, 2 ≤ p) :
    (∏ p ∈ P, (1 + 1 / ((p : ℝ)^2 - 1))) ≤ 2 := by
  have hcorr (p : ℕ) (hp : 2 ≤ p) : 1 ≤ (1 : ℝ) + 1 / ((p : ℝ)^2 - 1) := by
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
    have hden : 0 < (p : ℝ)^2 - 1 := by nlinarith
    exact le_add_of_nonneg_right (le_of_lt (one_div_pos.mpr hden))
  have hsub : P ⊆ Icc 2 (P.sup id + 1) := by
    intro p hp
    exact mem_Icc.mpr ⟨hP p hp, (Finset.le_sup (f := id) hp).trans (Nat.le_succ _)⟩
  calc
    _ ≤ ∏ n ∈ Icc 2 (P.sup id + 1), (1 + 1 / ((n : ℝ)^2 - 1)) := by
      apply prod_le_prod_of_subset_of_one_le₀ hsub
      · intro p hp
        exact zero_le_one.trans (hcorr p (hP p hp))
      · intro p hp _
        exact hcorr p (mem_Icc.mp hp).1
    _ = 2 * ((P.sup id : ℕ) + 1 : ℝ) / ((P.sup id : ℕ) + 2 : ℝ) :=
      euler_correction_interval_product (P.sup id)
    _ ≤ 2 := by
      apply (div_le_iff₀ (by positivity : (0 : ℝ) < (P.sup id : ℕ) + 2)).mpr
      linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem inverse_euler_factor_eq (p : ℕ) (hp : 2 ≤ p) :
    (1 : ℝ) + 1 / ((p : ℝ) - 1) =
      (1 + 1 / (p : ℝ)) * (1 + 1 / ((p : ℝ)^2 - 1)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h0 : (p : ℝ) ≠ 0 := by linarith
  have h1 : (p : ℝ) - 1 ≠ 0 := by linarith
  have h2 : (p : ℝ)^2 - 1 ≠ 0 := by nlinarith
  field_simp
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_inverse_prime_euler_product_le_twice (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) :
    (∏ p ∈ P, ((1 : ℝ) + 1 / ((p : ℝ) - 1))) ≤
      2 * ∏ p ∈ P, (1 + 1 / (p : ℝ)) := by
  calc
    _ = (∏ p ∈ P, (1 + 1 / (p : ℝ))) *
        ∏ p ∈ P, (1 + 1 / ((p : ℝ)^2 - 1)) := by
      rw [← prod_mul_distrib]
      exact prod_congr rfl (fun p hp => inverse_euler_factor_eq p (hP p hp).two_le)
    _ ≤ (∏ p ∈ P, (1 + 1 / (p : ℝ))) * 2 := by
      exact mul_le_mul_of_nonneg_left
        (euler_correction_product_le_two P (fun p hp => (hP p hp).two_le))
        (prod_nonneg (fun p _ => by positivity))
    _ = 2 * ∏ p ∈ P, (1 + 1 / (p : ℝ)) := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_inverse_prime_euler_product_le_log (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) {z : ℝ} (hz : 1 ≤ z)
    (hbound : ∀ p ∈ P, (p : ℝ) ≤ z) :
    (∏ p ∈ P, ((1 : ℝ) + 1 / ((p : ℝ) - 1))) ≤
      (2 * primeEulerProductUpperConstant) * Real.log (2 * z) := by
  calc
    _ ≤ 2 * ∏ p ∈ P, (1 + 1 / (p : ℝ)) :=
      finite_inverse_prime_euler_product_le_twice P hP
    _ ≤ 2 * (primeEulerProductUpperConstant * Real.log (2 * z)) :=
      mul_le_mul_of_nonneg_left (finite_prime_euler_product_le_log P hP hz hbound)
        (by norm_num)
    _ = _ := by ring
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem totient_sieve_prime_product_not_coprime (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (n : ℕ) :
    ¬ Nat.Coprime (∏ p ∈ P, p) n ↔ ∃ p ∈ P, p ∣ n := by
  constructor
  · intro h
    by_contra hnot
    apply h
    apply Nat.coprime_prod_left_iff.mpr
    intro p hp
    apply (hP p hp).coprime_iff_not_dvd.mpr
    intro hd
    exact hnot ⟨p, hp, hd⟩
  · rintro ⟨p, hp, hpn⟩ hc
    exact ((hP p hp).coprime_iff_not_dvd.mp
      ((Nat.coprime_prod_left_iff.mp hc) p hp)) hpn
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem totient_sieve_noncoprime_divisor_mass (P : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime) (n : ℕ) :
    (∑ d ∈ (∏ p ∈ P, p).divisors.filter (fun d => ¬ Nat.Coprime d n),
      1 / (Nat.totient d : ℝ)) ≤
      (∑ p ∈ P.filter (fun p => p ∣ n), 1 / ((p : ℝ) - 1)) *
        ∏ p ∈ P, (1 + 1 / ((p : ℝ) - 1)) := by
  classical
  calc
    _ = ∑ S ∈ P.powerset,
        if ¬ Nat.Coprime (∏ p ∈ S, p) n then
          1 / (Nat.totient (∏ p ∈ S, p) : ℝ) else 0 := by
      rw [sum_filter, totient_sieve_sum_divisors_eq_subsets P hP]
    _ = ∑ S ∈ P.powerset.filter (fun S => ∃ p ∈ S, p ∣ n),
        ∏ p ∈ S, 1 / ((p : ℝ) - 1) := by
      rw [sum_filter]
      apply sum_congr rfl
      intro S hS
      have hSP : ∀ p ∈ S, p.Prime := fun p hp => hP p ((mem_powerset.mp hS) hp)
      simp only [totient_sieve_prime_product_not_coprime S hSP n,
        totient_sieve_prime_product_reciprocal S hSP]
    _ ≤ _ := by
      apply totient_sieve_subset_union_bound
      intro p hp
      have hple : (1 : ℝ) < p := by exact_mod_cast (hP p hp).one_lt
      positivity
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem totient_sieve_noncoprime_mass_of_subset (P M : Finset ℕ)
    (hP : ∀ p ∈ P, p.Prime)
    (hM : M ⊆ (∏ p ∈ P, p).divisors) (n : ℕ) :
    (∑ d ∈ M.filter (fun d => ¬ Nat.Coprime d n), 1 / (Nat.totient d : ℝ)) ≤
      (∑ p ∈ P.filter (fun p => p ∣ n), 1 / ((p : ℝ) - 1)) *
        ∏ p ∈ P, (1 + 1 / ((p : ℝ) - 1)) := by
  apply le_trans _ (totient_sieve_noncoprime_divisor_mass P hP n)
  apply sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hM)
  intro d _ _
  positivity
section
variable
  (P M : Finset ℕ)
  (hP : ∀ p ∈ P, p.Prime)
  (hMsq : ∀ d ∈ M, Squarefree d)
  (hMprime : ∀ d ∈ M, d.primeFactors ⊆ P)
include P M hP hMsq hMprime
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem totient_sieve_squarefree_moduli_subset  :
    M ⊆ (∏ p ∈ P, p).divisors := by
  have hp0 : (∏ p ∈ P, p) ≠ 0 :=
    prod_ne_zero_iff.mpr (fun p hp => (hP p hp).ne_zero)
  intro d hd
  apply Nat.mem_divisors.mpr
  refine ⟨?_, hp0⟩
  rw [← Nat.prod_primeFactors_of_squarefree (hMsq d hd)]
  exact prod_dvd_prod_of_subset d.primeFactors P (fun p => p) (hMprime d hd)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem totient_sieve_squarefree_noncoprime_mass  (n : ℕ) :
    (∑ d ∈ M.filter (fun d => ¬ Nat.Coprime d n), 1 / (Nat.totient d : ℝ)) ≤
      (∑ p ∈ P.filter (fun p => p ∣ n), 1 / ((p : ℝ) - 1)) *
        ∏ p ∈ P, (1 + 1 / ((p : ℝ) - 1)) :=
  totient_sieve_noncoprime_mass_of_subset P M hP
    (totient_sieve_squarefree_moduli_subset P M hP hMsq hMprime) n
end
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_pair_or_event_mass_le {X Y : Type*} [Fintype X] [Fintype Y]
    (μ : X → ℝ) (ν : Y → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y)
    (hμmass : ∑ x, μ x = 1) (hνmass : ∑ y, ν y = 1)
    (A : X → Prop) (B : Y → Prop) [DecidablePred A] [DecidablePred B] :
    finitePairEventMass μ ν (fun x y => A x ∨ B y) ≤
      (∑ x, if A x then μ x else 0) + ∑ y, if B y then ν y else 0 := by
  calc
    _ ≤ ∑ x, ∑ y, ((if A x then μ x else 0) * ν y + μ x * (if B y then ν y else 0)) := by
      apply Finset.sum_le_sum
      intro x _
      apply Finset.sum_le_sum
      intro y _
      by_cases ha : A x <;> by_cases hb : B y <;> simp [ha, hb, mul_nonneg (hμ x) (hν y)]
    _ = ((∑ x, if A x then μ x else 0) * ∑ y, ν y) +
        (∑ x, μ x) * ∑ y, if B y then ν y else 0 := by
      simp only [Finset.sum_add_distrib, Finset.sum_mul_sum]
    _ = _ := by rw [hμmass, hνmass, mul_one, one_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_pair_discarded_mass_le {X Y D E : Type*} [Fintype X] [Fintype Y]
    [DecidableEq D] [DecidableEq E] (μ : X → ℝ) (ν : Y → ℝ)
    (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y)
    (hμmass : ∑ x, μ x = 1) (hνmass : ∑ y, ν y = 1)
    (cellX : X → D) (cellY : Y → E) {ξ : ℝ} (hξ : 0 ≤ ξ) :
    finitePairEventMass μ ν (fun x y =>
      cellX x ∉ finiteRetainedCells μ cellX ξ ∨ cellY y ∉ finiteRetainedCells ν cellY ξ) ≤
      ((finiteOccupiedCells cellX).card + (finiteOccupiedCells cellY).card : ℝ) * ξ := by
  have h := finite_pair_or_event_mass_le μ ν hμ hν hμmass hνmass
    (fun x => cellX x ∉ finiteRetainedCells μ cellX ξ)
    (fun y => cellY y ∉ finiteRetainedCells ν cellY ξ)
  have hx := finite_discarded_cell_mass_le μ cellX hξ
  have hy := finite_discarded_cell_mass_le ν cellY hξ
  calc
    _ ≤ _ := h
    _ ≤ (finiteOccupiedCells cellX).card * ξ + (finiteOccupiedCells cellY).card * ξ :=
      (add_le_add) hx hy
    _ = _ := by ring
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def globalBirthGhostParticleRow {P : Type*} [Fintype P] [DecidableEq P]
    (n : P → ℕ) [∀ p, NeZero (n p)] {N : ℕ}
    (β : P → ℝ) (η V ρ : ℝ) (cap : ℕ) (H : Finset P)
    (old : Fin N → UnrestrictedResidueParticle n)
    (G : Finset P → FiniteOrderedTuple (UnrestrictedResidueParticle n) → ℂ) : ℂ :=
  ∑ b ∈ range (cap + 1), ∑ S : Finset (Fin N),
    (((∏ j ∈ S, physicalGhostRetention n (1 - η) ρ (old j)) *
      ∏ j ∈ univ \ S, physicalGhostTermination n (1 - η) ρ (old j) : ℝ) : ℂ) *
      (∑ z : Fin b → UnrestrictedResidueParticle n,
        ((∏ j, physicalGhostBirth n (1 - η) ρ V (z j) *
          unrestrictedResidueWeight (fun p => β p / V) (z j) : ℝ) : ℂ) *
        (if Function.Injective (fun j => (z j).1) ∧ (∀ j, (z j).1 ∉ H) ∧ S.card + b ≤ cap
        then G (H ∪ univ.image (fun j => (z j).1)) (retainedBirthTuple old S z) else 0)) /
      (b.factorial : ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_ghost_visit_eq_particle_row {P : Type*} [Fintype P] [DecidableEq P]
    (n : P → ℕ) [∀ p, NeZero (n p)] {N : ℕ}
    (β : P → ℝ) (η V ρ : ℝ) (cap : ℕ) (H : Finset P)
    (old : Fin N → UnrestrictedResidueParticle n)
    (G : Finset P → FiniteOrderedTuple (UnrestrictedResidueParticle n) → ℂ) :
    globalBirthGhostVisitRawRow (fun _ => 0) β η V ρ cap H old G =
      globalBirthGhostParticleRow n β η V ρ cap H old G := by
  rw [global_birth_ghost_visit_cap_range]
  unfold globalBirthGhostVisitCapRow globalBirthGhostParticleRow
  rw [sum_comm]
  apply sum_congr rfl
  intro b _
  let F : Finset (Fin N) → ℂ := fun S =>
    ∑ f : Fin b → P, (((-η * V / ρ) ^ b * (∏ j, β (f j) / V) : ℝ) : ℂ) *
      (if Function.Injective f ∧ (∀ j, f j ∉ H) ∧ S.card + b ≤ cap
        then G (H ∪ univ.image f) (retainedBirthTuple old S (fun j => ⟨f j, 0⟩)) else 0)
  calc
    _ = (∑ T ∈ (globalBirthVisitZeroIndices (fun _ => 0) old).powerset,
        (((-η / ρ) ^ T.card * ((1 - η) / ρ ^ 2) ^
          (globalBirthVisitZeroIndices (fun _ => 0) old \ T).card : ℝ) : ℂ) * F (univ \ T)) /
        (b.factorial : ℂ) := by
      rw [sum_div]
      apply sum_congr rfl
      intro T _
      dsimp only [F]
      rw [mul_sum, sum_div]
      apply sum_congr rfl
      intro f _
      split_ifs
      · push_cast
        ring
      · simp only [mul_zero, zero_div]
    _ = (∑ S : Finset (Fin N),
        (((∏ j ∈ S, physicalGhostRetention n (1 - η) ρ (old j)) *
          ∏ j ∈ univ \ S, physicalGhostTermination n (1 - η) ρ (old j) : ℝ) : ℂ) * F S) /
        (b.factorial : ℂ) := by
      rw [physical_ghost_old_event_sum]
    _ = _ := by
      rw [sum_div]
      apply sum_congr rfl
      intro S _
      apply congrArg (fun z : ℂ =>
        (((∏ j ∈ S, physicalGhostRetention n (1 - η) ρ (old j)) *
          ∏ j ∈ univ \ S, physicalGhostTermination n (1 - η) ρ (old j) : ℝ) : ℂ) * z /
          (b.factorial : ℂ))
      exact physical_ghost_birth_tuple_sum n β η V ρ b
        (fun z => if Function.Injective (fun j => (z j).1) ∧
          (∀ j, (z j).1 ∉ H) ∧ S.card + b ≤ cap
          then G (H ∪ univ.image (fun j => (z j).1)) (retainedBirthTuple old S z) else 0)
end
section
open Finset Classical
section
variable {J K G : Type*} [Fintype G] [DecidableEq G]
  {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
  {M : G → ℕ} (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*) [∀ k c, Fintype (A k c)]
  (Δ D : ∀ k c, A k c → G → ℤ) (ω : ∀ k c, A k c → ℝ)
  (μ : ∀ g, P g → ℝ) (q : J → ℝ) (ρ : ℝ) (V : G → ℝ)
end
end
section
open scoped BigOperators Classical
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  [sharedInstance2 : DecidableEq G]
  {I X : G → Type*}
  [sharedInstance4 : ∀ g, Fintype (I g)]
  [sharedInstance5 : ∀ g, DecidableEq (I g)]
  [sharedInstance6 : ∀ g, Fintype (X g)]
  (μ : ∀ g, X g → ℝ)
  (hμ : ∀ g x, 0 ≤ μ g x)
  (hmass : ∀ g, ∑ x, μ g x = 1)
  (A B : ∀ g, Finset (I g))
  (hAB : ∀ g, Disjoint (A g) (B g))
include G sharedInstance1 sharedInstance2 I X sharedInstance4 sharedInstance5 sharedInstance6 μ hμ hmass A B hAB
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_symmetric_probe_tensor_energy  (hm : ∀ g, 0 < (A g).card)
    (s : Finset G) (f : (∀ g, I g → X g) → ℂ) (hf : ∀ g, finiteGroupSlotSymmetric g f) :
    finiteWeightedEnergy (finiteProductWeight (fun g => finiteProductWeight (fun _ : I g => μ g)))
      (finiteCoordinateFinsetAction (fun (g : G) (v : (I g → X g) → ℂ) => finiteCoordinateComponent (fun _ : I g => μ g)
        (A g) (A g ∪ B g).toList v) s f) ≤
      (∏ g ∈ s, (((B g).card : ℝ) ^ (B g).card / ((A g).card : ℝ) ^ (B g).card)) *
        finiteWeightedEnergy (finiteProductWeight (fun g => finiteProductWeight (fun _ : I g => μ g))) f := by
  have h := finite_projected_probe_tensor_energy μ hμ hmass A B hAB hm s f
  unfold finiteCoordinateFinsetAction at h ⊢
  rw [finite_group_symmetrized_compose_eq (I := I) (X := X)
    (fun (g : G) (v : (I g → X g) → ℂ) => finiteCoordinateComponent (fun _ : I g => μ g) (A g) (A g ∪ B g).toList v)
    s.toList (Finset.nodup_toList s) f hf] at h
  exact h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_symmetric_probe_tensor_uniform
    (m ell : ℕ) (hm : 0 < m) (hA : ∀ g, (A g).card = m) (hB : ∀ g, (B g).card = ell)
    (s : Finset G) (f : (∀ g, I g → X g) → ℂ) (hf : ∀ g, finiteGroupSlotSymmetric g f) :
    finiteWeightedEnergy (finiteProductWeight (fun g => finiteProductWeight (fun _ : I g => μ g)))
      (finiteCoordinateFinsetAction (fun (g : G) (v : (I g → X g) → ℂ) => finiteCoordinateComponent (fun _ : I g => μ g)
        (A g) (A g ∪ B g).toList v) s f) ≤
      (((ell : ℝ) ^ ell / (m : ℝ) ^ ell) ^ s.card) *
        finiteWeightedEnergy (finiteProductWeight (fun g => finiteProductWeight (fun _ : I g => μ g))) f := by
  simpa only [hA, hB, Finset.prod_const] using finite_symmetric_probe_tensor_energy
    μ hμ hmass A B hAB (fun g => (hA g).symm ▸ hm) s f hf
end
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fullActivePermutation_mul {G : Type*} {P Z : G → Type*} {M : G → ℕ} {B : ℕ}
    (σ τ : FullActiveSlotPermutations M) (x : ProductBoundedOrderedState P Z M B) :
    fullActivePermutation σ (fullActivePermutation τ x) = fullActivePermutation (τ * σ) x := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fullActiveAverage_invariant {G : Type*} [Fintype G] [DecidableEq G]
    {P Z : G → Type*} {M : G → ℕ} {B : ℕ}
    (f : ProductBoundedOrderedState P Z M B → ℂ) (τ : FullActiveSlotPermutations M)
    (x : ProductBoundedOrderedState P Z M B) :
    fullActiveAverage f (fullActivePermutation τ x) = fullActiveAverage f x := by
  simp only [fullActiveAverage, fullActivePermutation_mul, fullActivePermutationWeight]
  exact Equiv.sum_comp (Equiv.mulLeft τ)
    (fun σ => (((Fintype.card (FullActiveSlotPermutations M) : ℝ)⁻¹ : ℝ) : ℂ) *
      f (fullActivePermutation σ x))
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def globalBirthBoundedEdgePhase {P : Type*} [DecidableEq P]
    (n : P → ℕ) (Δ D : ℤ) (t B : ℕ) (target : Fin t → P) (H : Finset P) :
    UnrestrictedBoundedPhase n Δ D t B :=
  fun s _stores promotions e fresh =>
    if unrestrictedEdgeTarget s.2.2 Sigma.fst promotions e fresh = target ∧
      (∀ i, fresh i ∉ H) then 1 else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_bounded_edge_phase_norm_le {P : Type*} [DecidableEq P]
    (n : P → ℕ) (Δ D : ℤ) (t B : ℕ) (target : Fin t → P) (H : Finset P)
    (s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B)
    (stores promotions : Finset (Fin t))
    (e : promotions ↪ unrestrictedResidueEligible n Δ D s.2.2)
    (fresh : UnrestrictedFreshLabels P promotions) :
    ‖globalBirthBoundedEdgePhase n Δ D t B target H s stores promotions e fresh‖ ≤ 1 := by
  unfold globalBirthBoundedEdgePhase
  split_ifs <;> norm_num
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_edge_raw_row_bounded_events {P : Type*}
    [Fintype P] [DecidableEq P] (n : P → ℕ) (Δ D : ℤ) (t B : ℕ)
    (source target : Fin t ↪ P)
    (hsource : ∀ i, ¬ (n (source i) : ℤ) ∣ D)
    (htarget : ∀ i, ¬ (n (target i) : ℤ) ∣ D)
    (H : Finset P) (q : BoundedOrderedTuple (UnrestrictedResidueParticle n) B)
    (β : P → ℝ) (ρ V : ℝ)
    (F : Finset P → FiniteOrderedTuple (UnrestrictedResidueParticle n) → ℂ) :
    globalBirthEdgeRawRow source target (fun p => (Δ : ZMod (n p))) H q.2
      (globalBirthRawHitIndices (fun p => (Δ : ZMod (n p)))
        (boundedOrderedTupleToFinite q)) β ρ V B F =
    ∑ e : UnrestrictedBoundedEvent n Δ D t B (source, q),
      (unrestrictedBoundedEventWeight n Δ D (fun p => β p / V) ρ V t B (source, q) e : ℂ) *
        globalBirthBoundedEdgePhase n Δ D t B target H (source, q)
          e.1 e.2.1 e.2.2.1 e.2.2.2 *
        F (H ∪ univ.image (unrestrictedBoundedEventTarget n Δ D t B (source, q) e).1)
          (boundedOrderedTupleToFinite (unrestrictedBoundedEventTarget n Δ D t B (source, q) e).2) := by
  refine (global_birth_edge_raw_row_eq_residue_action n Δ D source target hsource htarget
    H q.2 β ρ V B F).trans ?_
  exact unrestricted_residue_action_raw_event_sum n Δ D (fun p => β p / V) ρ V t B
    (globalBirthBoundedEdgePhase n Δ D t B target H)
    (fun target' q' => F (H ∪ univ.image target') q') (source, q)
end
section
open Finset
end
end Bounty
end
