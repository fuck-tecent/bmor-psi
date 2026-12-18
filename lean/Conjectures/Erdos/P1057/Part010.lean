import Conjectures.Erdos.P1057.Part009

section
namespace Bounty
open scoped Topology BigOperators
section
open Finset
section
variable
  {I : Type*}
  [sharedInstance1 : Fintype I]
  [sharedInstance2 : DecidableEq I]
  (x : I → ℕ)
  (free : I)
  (midpoint : ℝ)
  (hx : ∀ i : {i : I // i ≠ free}, x i.val ≠ 0)
include I sharedInstance1 sharedInstance2 x free midpoint hx
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem completed_slot_log_sum_nat_product  :
    (∑ i, completedSlotLog x free midpoint i) = midpoint +
      Real.log ((∏ i : {i : I // i ≠ free}, x i.val : ℕ) : ℝ) := by
  simpa only [Nat.cast_prod] using completed_slot_log_sum x free midpoint hx
end
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cleanActiveDensity {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (b : (g : G) → P g → ℝ)
    (L : (g : G) → PhysicalSlots J ell → P g) : ℝ :=
  ∏ g, ∏ s, 1 / b g (L g s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cleanSharedDensity {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (b : (g : G) → P g → ℝ)
    (C : G → Finset (Fin J)) (L : (g : G) → PhysicalSlots J ell → P g) : ℝ :=
  ∏ g, ∏ s ∈ physicalSharedSlots (ell := ell) (C g), 1 / b g (L g s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cleanUnsharedDensity {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (b : (g : G) → P g → ℝ)
    (C : G → Finset (Fin J)) (L : (g : G) → PhysicalSlots J ell → P g) : ℝ :=
  ∏ g, ∏ s ∈ physicalUnsharedSlots (ell := ell) (C g), 1 / b g (L g s)
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  {P : G → Finset ℕ}
  {J ell : ℕ}
  (b : (g : G) → P g → ℝ)
include G sharedInstance1 P J ell b
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_active_density_split
    (C : G → Finset (Fin J)) (L : (g : G) → PhysicalSlots J ell → P g) :
    cleanActiveDensity b L = cleanSharedDensity b C L * cleanUnsharedDensity b C L := by
  unfold cleanActiveDensity cleanSharedDensity cleanUnsharedDensity physicalUnsharedSlots
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro g hg
  exact (prod_mul_prod_compl _ _).symm
end
end
section
open Finset
section
variable
  {I : Type*}
  (S : Finset I)
  (b ε : I → ℝ)
  (hb0 : ∀ i ∈ S, 0 ≤ b i)
  (hb1 : ∀ i ∈ S, b i ≤ 1)
  (hε : ∀ i ∈ S, 0 ≤ ε i)
  (hlo : ∀ i ∈ S, 1 - ε i ≤ b i)
include I S b ε hb0 hb1 hε hlo
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_baseline_product_lower  :
    1 - ∑ i ∈ S, ε i ≤ ∏ i ∈ S, b i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert i S hi ih =>
    rw [sum_insert hi, prod_insert hi]
    have hSi : ∀ j ∈ S, j ∈ insert i S := fun j hj => mem_insert_of_mem hj
    have hih := ih (fun j hj => hb0 j (hSi j hj))
      (fun j hj => hb1 j (hSi j hj)) (fun j hj => hε j (hSi j hj))
      (fun j hj => hlo j (hSi j hj))
    have hi0 := hb0 i (mem_insert_self i S)
    have hi1 := hb1 i (mem_insert_self i S)
    have hil := hlo i (mem_insert_self i S)
    have hsum : 0 ≤ ∑ j ∈ S, ε j := sum_nonneg (fun j hj => hε j (hSi j hj))
    have hm := mul_le_mul_of_nonneg_left hih hi0
    nlinarith [mul_nonneg (sub_nonneg.mpr hi1) hsum]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_inverse_baseline_product_bounds
    (hsmall : ∑ i ∈ S, ε i ≤ 1 / 2) :
    1 ≤ ∏ i ∈ S, 1 / b i ∧
      (∏ i ∈ S, 1 / b i) ≤ 1 + 2 * ∑ i ∈ S, ε i := by
  have hs : 0 ≤ ∑ i ∈ S, ε i := sum_nonneg hε
  have hprod := finite_baseline_product_lower S b ε hb0 hb1 hε hlo
  have hp0 : 0 < ∏ i ∈ S, b i := by linarith
  have hp1 : (∏ i ∈ S, b i) ≤ 1 := prod_le_one₀ hb0 hb1
  have heq : (∏ i ∈ S, 1 / b i) = 1 / ∏ i ∈ S, b i := by
    simp only [one_div, prod_inv_distrib]
  rw [heq]
  constructor
  · exact (le_div_iff₀ hp0).mpr (by simpa using hp1)
  · apply (div_le_iff₀ hp0).mpr
    have hm := mul_le_mul_of_nonneg_left hprod (by linarith : 0 ≤ 1 + 2 * ∑ i ∈ S, ε i)
    nlinarith [mul_nonneg hs (show 0 ≤ 1 - 2 * ∑ i ∈ S, ε i by linarith)]
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sqrt_density_sub_one_bounds {d E : ℝ} (hE : 0 ≤ E)
    (hd : 1 ≤ d) (hdE : d ≤ 1 + 2 * E) :
    0 ≤ Real.sqrt d - 1 ∧ Real.sqrt d - 1 ≤ E := by
  have hd0 : 0 ≤ d := le_trans zero_le_one hd
  have hs := Real.sq_sqrt hd0
  have hp := Real.sqrt_nonneg d
  constructor
  · nlinarith
  · nlinarith [sq_nonneg E]
section
variable
  {I : Type*}
  (S : Finset I)
  (T p : I → ℝ)
  (hT : ∀ i ∈ S, 0 ≤ T i)
  (hp : ∀ i ∈ S, 0 < p i)
  (hsmall : ∑ i ∈ S, T i / p i ≤ 1 / 2)
include I S T p hT hp hsmall
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem memory_lifespan_inverse_product_bounds  :
    1 ≤ ∏ i ∈ S, 1 / (1 - T i / p i) ∧
      (∏ i ∈ S, 1 / (1 - T i / p i)) ≤ 1 + 2 * ∑ i ∈ S, T i / p i := by
  have he (i) (hi : i ∈ S) : 0 ≤ T i / p i := div_nonneg (hT i hi) (hp i hi).le
  have hb0 (i) (hi : i ∈ S) : 0 ≤ 1 - T i / p i := by
    have hle := single_le_sum he hi
    linarith
  exact finite_inverse_baseline_product_bounds S (fun i => 1 - T i / p i)
    (fun i => T i / p i) hb0 (fun i hi => by linarith [he i hi]) he
    (fun _ _ => le_rfl) hsmall
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem memory_lifespan_inverse_sqrt_bounds  :
    0 ≤ Real.sqrt (∏ i ∈ S, 1 / (1 - T i / p i)) - 1 ∧
      Real.sqrt (∏ i ∈ S, 1 / (1 - T i / p i)) - 1 ≤ ∑ i ∈ S, T i / p i := by
  obtain ⟨h1, h2⟩ := memory_lifespan_inverse_product_bounds S T p hT hp hsmall
  exact sqrt_density_sub_one_bounds (sum_nonneg (fun i hi => div_nonneg (hT i hi) (hp i hi).le)) h1 h2
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem memory_lifespan_uniform_density_bounds {I : Type*} (S : Finset I)
    (p : I → ℝ) {T P₀ : ℝ} (hT : 0 ≤ T) (hP₀ : 0 < P₀)
    (hp : ∀ i ∈ S, P₀ ≤ p i) (hsmall : (S.card : ℝ) * T / P₀ ≤ 1 / 2) :
    (1 ≤ ∏ i ∈ S, 1 / (1 - T / p i) ∧
      (∏ i ∈ S, 1 / (1 - T / p i)) ≤ 1 + 2 * ((S.card : ℝ) * T / P₀)) ∧
    (0 ≤ Real.sqrt (∏ i ∈ S, 1 / (1 - T / p i)) - 1 ∧
      Real.sqrt (∏ i ∈ S, 1 / (1 - T / p i)) - 1 ≤ (S.card : ℝ) * T / P₀) := by
  have hsum : (∑ i ∈ S, T / p i) ≤ (S.card : ℝ) * T / P₀ := by
    calc
      _ ≤ ∑ _i ∈ S, T / P₀ := sum_le_sum (fun i hi => div_le_div_of_nonneg_left hT hP₀ (hp i hi))
      _ = _ := by simp [mul_div_assoc]
  obtain ⟨h1, h2⟩ := memory_lifespan_inverse_product_bounds S (fun _ => T) p
    (fun _ _ => hT) (fun i hi => hP₀.trans_le (hp i hi)) (hsum.trans hsmall)
  obtain ⟨hs1, hs2⟩ := memory_lifespan_inverse_sqrt_bounds S (fun _ => T) p
    (fun _ _ => hT) (fun i hi => hP₀.trans_le (hp i hi)) (hsum.trans hsmall)
  exact ⟨⟨h1, h2.trans (by linarith)⟩, hs1, hs2.trans hsum⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_lifespan_tilt_density_bounds {I G : Type*} [Fintype I]
    {P : G → Finset ℕ} (γ : I → G) (labels : ∀ i, P (γ i))
    (b : ∀ g, P g → ℝ) {T P₀ : ℝ} (hT : 0 ≤ T) (hP₀ : 0 < P₀)
    (hp : ∀ i, P₀ ≤ ((labels i).val : ℝ))
    (hb : ∀ i, b (γ i) (labels i) = 1 - T / ((labels i).val : ℝ))
    (hsmall : (Fintype.card I : ℝ) * T / P₀ ≤ 1 / 2) :
    (1 ≤ ∏ i, 1 / b (γ i) (labels i) ∧
      (∏ i, 1 / b (γ i) (labels i)) ≤ 1 + 2 * ((Fintype.card I : ℝ) * T / P₀)) ∧
    (0 ≤ Real.sqrt (∏ i, 1 / b (γ i) (labels i)) - 1 ∧
      Real.sqrt (∏ i, 1 / b (γ i) (labels i)) - 1 ≤ (Fintype.card I : ℝ) * T / P₀) := by
  simp_rw [hb]
  exact memory_lifespan_uniform_density_bounds univ
    (fun i => ((labels i).val : ℝ)) hT hP₀ (fun i _ => hp i) (by simpa using hsmall)
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_tilted_birth_product_eq {I G : Type*} [Fintype I]
    {P : G → Finset ℕ} (V : G → ℝ) (γ : I → G)
    (b : ∀ g, P g → ℝ) (labels : ∀ i, P (γ i)) :
    (∏ i, tiltedPhysicalBirthLaw V (γ i) (b (γ i)) (labels i)) =
      (∏ i, physicalLabelLaw V (γ i) (labels i)) *
        ∏ i, 1 / b (γ i) (labels i) := by
  simp only [tiltedPhysicalBirthLaw, div_eq_mul_inv, one_mul,
    Finset.prod_mul_distrib]
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def unrestrictedCleanPromotion (t : ℕ) {N : ℕ} (eligible : Finset (Fin N)) :
    (∅ : Finset (Fin t)) ↪ eligible := Function.Embedding.ofIsEmpty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_clean_promotion_unique {t N : ℕ} (eligible : Finset (Fin N))
    (e : (∅ : Finset (Fin t)) ↪ eligible) : e = unrestrictedCleanPromotion t eligible := by
  ext s
  exact (notMem_empty s.val s.property).elim
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_clean_selected_indices {t N : ℕ} (eligible : Finset (Fin N)) :
    promotionSelectedIndices (unrestrictedCleanPromotion t eligible) = ∅ := by
  apply card_eq_zero.mp
  rw [promotionSelectedIndices_card]
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_clean_survivors {t N : ℕ} (eligible : Finset (Fin N)) :
    unrestrictedEdgeSurvivors (unrestrictedCleanPromotion t eligible) = univ := by
  rw [unrestrictedEdgeSurvivors, unrestricted_clean_selected_indices, sdiff_empty]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def unrestrictedCleanSurvivorEquiv (t : ℕ) {N : ℕ}
    (eligible : Finset (Fin N)) :
    unrestrictedEdgeSurvivors (unrestrictedCleanPromotion t eligible) ≃ Fin N where
  toFun j := j.val
  invFun j := ⟨j, by rw [unrestricted_clean_survivors]; exact mem_univ j⟩
  left_inv _ := rfl
  right_inv _ := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def unrestrictedCleanIndexEquiv (t : ℕ) {N : ℕ}
    (eligible : Finset (Fin N)) :
    Fin ((unrestrictedEdgeSurvivors (unrestrictedCleanPromotion t eligible)).card + 0) ≃ Fin N :=
  (retainedBirthIndexEquiv _ 0).trans
    ((Equiv.sumEmpty _ (Fin 0)).trans (unrestrictedCleanSurvivorEquiv t eligible))
section
variable
  {P Z : Type*}
  {t N : ℕ}
  (source : Fin t → P)
  (old : Fin N → Z)
  (seed : P → Z)
  (transport : Z → Z)
  (eligible : Finset (Fin N))
include P Z t N source old seed transport eligible
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_clean_output_apply
    (j : Fin (unrestrictedEdgeOutput source old seed transport ∅ ∅
      (unrestrictedCleanPromotion t eligible)).1) :
    (unrestrictedEdgeOutput source old seed transport ∅ ∅
      (unrestrictedCleanPromotion t eligible)).2 j =
      transport (old (unrestrictedCleanIndexEquiv t eligible j)) := by
  change Fin ((unrestrictedEdgeSurvivors (unrestrictedCleanPromotion t eligible)).card + 0) at j
  change (retainedBirthTuple (transport ∘ old)
    (unrestrictedEdgeSurvivors (unrestrictedCleanPromotion t eligible))
    (transport ∘ unrestrictedStoredTuple source seed ∅)).2 j = _
  refine Eq.trans (retained_birth_tuple_apply_index_equiv (b := 0) (transport ∘ old)
    (unrestrictedEdgeSurvivors (unrestrictedCleanPromotion t eligible))
    (transport ∘ unrestrictedStoredTuple source seed ∅) j) ?_
  have hi : unrestrictedCleanIndexEquiv t eligible j =
      unrestrictedCleanSurvivorEquiv t eligible
        (Equiv.sumEmpty _ (Fin 0)
          (retainedBirthIndexEquiv
            (unrestrictedEdgeSurvivors (unrestrictedCleanPromotion t eligible)) 0 j)) := rfl
  rw [hi]
  generalize hk : retainedBirthIndexEquiv
    (unrestrictedEdgeSurvivors (unrestrictedCleanPromotion t eligible)) 0 j = k
  cases k with
  | inl k => rfl
  | inr k => exact Fin.elim0 k
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_clean_output_length  :
    (unrestrictedEdgeOutput source old seed transport ∅ ∅
      (unrestrictedCleanPromotion t eligible)).1 = N := by
  change (unrestrictedEdgeMemory old transport (unrestrictedStoredTuple source seed ∅)
    (unrestrictedCleanPromotion t eligible)).1 = N
  rw [unrestrictedEdgeMemory_length]
  simp
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ordered_tuple_symmetric_of_index_equiv {Z K : Type*}
    (F : FiniteOrderedTuple Z → K) (hF : OrderedTupleSymmetric F)
    (q : FiniteOrderedTuple Z) {N : ℕ} (p : Fin N → Z)
    (e : Fin q.1 ≃ Fin N) (hv : ∀ j, q.2 j = p (e j)) : F q = F ⟨N, p⟩ := by
  rcases q with ⟨n, q⟩
  have hn : n = N := by simpa only [Fintype.card_fin] using Fintype.card_congr e
  subst n
  have hq : q = p ∘ e := funext hv
  change F ⟨N, q⟩ = _
  rw [hq]
  exact hF N p e
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_clean_output_symmetric {P Z K : Type*} {t N : ℕ}
    (source : Fin t → P) (old : Fin N → Z) (seed : P → Z) (transport : Z → Z)
    (eligible : Finset (Fin N)) (F : FiniteOrderedTuple Z → K)
    (hF : OrderedTupleSymmetric F) :
    F (unrestrictedEdgeOutput source old seed transport ∅ ∅
      (unrestrictedCleanPromotion t eligible)) = F ⟨N, transport ∘ old⟩ :=
  ordered_tuple_symmetric_of_index_equiv F hF _ (transport ∘ old)
    (unrestrictedCleanIndexEquiv t eligible)
    (unrestricted_clean_output_apply source old seed transport eligible)
section
variable
  {P Z : Type*}
  {t N : ℕ}
  (source : Fin t → P)
  (old : Fin N → Z)
  (seed : P → Z)
  (transport : Z → Z)
include P Z t N source old seed transport
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_clean_output_count
    (eligible : Finset (Fin N)) (hit : Z → Prop) :
    orderedPredicateCount (unrestrictedEdgeOutput source old seed transport ∅ ∅
      (unrestrictedCleanPromotion t eligible)) hit =
      orderedPredicateCount ⟨N, transport ∘ old⟩ hit := by
  unfold orderedPredicateCount
  calc
    _ = ∑ j, if hit (transport (old (unrestrictedCleanIndexEquiv t eligible j))) then 1 else 0 := by
      apply sum_congr rfl
      intro j _
      rw [unrestricted_clean_output_apply]
    _ = _ := (unrestrictedCleanIndexEquiv t eligible).sum_comp
      (fun j => if hit (transport (old j)) then (1 : ℕ) else 0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_clean_event_mass
    (hit : Z → Prop) (μ : P → ℝ) (ρ V : ℝ) (eligible : Finset (Fin N))
    (fresh : UnrestrictedFreshLabels P (∅ : Finset (Fin t))) :
    unrestrictedEdgeEventMass source old seed transport hit μ ρ V ∅ ∅
      (unrestrictedCleanPromotion t eligible) fresh =
      (ρ ^ orderedPredicateCount ⟨N, old⟩ hit *
        ρ ^ orderedPredicateCount ⟨N, transport ∘ old⟩ hit) *
        unrestrictedFreshWeight μ ∅ fresh := by
  unfold unrestrictedEdgeEventMass
  rw [unrestricted_clean_output_count]
  simp only [card_empty, pow_zero, div_one]
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def unrestrictedCleanFreshSlotEquiv (t : ℕ) :
    {j : Fin t // j ∉ (∅ : Finset (Fin t))} ≃ Fin t where
  toFun j := j.val
  invFun j := ⟨j, notMem_empty j⟩
  left_inv _ := rfl
  right_inv _ := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def unrestrictedCleanFreshEquiv (P : Type*) (t : ℕ) :
    UnrestrictedFreshLabels P (∅ : Finset (Fin t)) ≃ (Fin t → P) where
  toFun fresh j := fresh ((unrestrictedCleanFreshSlotEquiv t).symm j)
  invFun target j := target j.val
  left_inv _ := rfl
  right_inv _ := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_clean_target {P Z : Type*} {t N : ℕ}
    (old : Fin N → Z) (label : Z → P) (eligible : Finset (Fin N))
    (fresh : UnrestrictedFreshLabels P (∅ : Finset (Fin t))) :
    unrestrictedEdgeTarget old label ∅ (unrestrictedCleanPromotion t eligible) fresh =
      unrestrictedCleanFreshEquiv P t fresh := by
  funext j
  simp only [unrestrictedEdgeTarget, unrestrictedTargetLabels, notMem_empty]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_clean_fresh_weight {P : Type*} {t : ℕ} (μ : P → ℝ)
    (fresh : UnrestrictedFreshLabels P (∅ : Finset (Fin t))) :
    unrestrictedFreshWeight μ ∅ fresh =
      ∏ j, μ (unrestrictedCleanFreshEquiv P t fresh j) := by
  exact (unrestrictedCleanFreshSlotEquiv t).prod_comp
    (fun j => μ (unrestrictedCleanFreshEquiv P t fresh j))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_clean_fresh_complex_sum {P : Type*} [Fintype P] {t : ℕ}
    (μ : P → ℝ) (G : (Fin t → P) → ℂ) :
    (∑ fresh : UnrestrictedFreshLabels P (∅ : Finset (Fin t)),
      (unrestrictedFreshWeight μ ∅ fresh : ℂ) * G (unrestrictedCleanFreshEquiv P t fresh)) =
      ∑ target : Fin t → P, ((∏ j, μ (target j) : ℝ) : ℂ) * G target := by
  simp_rw [unrestricted_clean_fresh_weight]
  exact (unrestrictedCleanFreshEquiv P t).sum_comp
    (fun target => ((∏ j, μ (target j) : ℝ) : ℂ) * G target)
section
variable
  {P Z : Type*}
  [sharedInstance1 : Fintype P]
  {t N : ℕ}
  (source : Fin t → P)
  (old : Fin N → Z)
  (label : Z → P)
  (seed : P → Z)
  (transport : Z → Z)
  (hit : Z → Prop)
  (μ : P → ℝ)
  (ρ V : ℝ)
  (eligible : Finset (Fin N))
include P Z sharedInstance1 t N source old label seed transport hit μ ρ V eligible
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_clean_event_complex_sum  (G : (Fin t → P) → ℂ) :
    (∑ fresh : UnrestrictedFreshLabels P (∅ : Finset (Fin t)),
      (unrestrictedEdgeEventMass source old seed transport hit μ ρ V ∅ ∅
        (unrestrictedCleanPromotion t eligible) fresh : ℂ) *
        G (unrestrictedEdgeTarget old label ∅ (unrestrictedCleanPromotion t eligible) fresh)) =
      ((ρ ^ orderedPredicateCount ⟨N, old⟩ hit *
        ρ ^ orderedPredicateCount ⟨N, transport ∘ old⟩ hit : ℝ) : ℂ) *
        ∑ target : Fin t → P, ((∏ j, μ (target j) : ℝ) : ℂ) * G target := by
  simp_rw [unrestricted_clean_event_mass, unrestricted_clean_target,
    Complex.ofReal_mul, mul_assoc]
  rw [← mul_sum, ← mul_sum, unrestricted_clean_fresh_complex_sum]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_clean_symmetric_continuation
    (F : (Fin t → P) → FiniteOrderedTuple Z → ℂ)
    (hF : ∀ target, OrderedTupleSymmetric (F target)) :
    (∑ fresh : UnrestrictedFreshLabels P (∅ : Finset (Fin t)),
      (unrestrictedEdgeEventMass source old seed transport hit μ ρ V ∅ ∅
        (unrestrictedCleanPromotion t eligible) fresh : ℂ) *
        F (unrestrictedEdgeTarget old label ∅ (unrestrictedCleanPromotion t eligible) fresh)
          (unrestrictedEdgeOutput source old seed transport ∅ ∅
            (unrestrictedCleanPromotion t eligible))) =
      ((ρ ^ orderedPredicateCount ⟨N, old⟩ hit *
        ρ ^ orderedPredicateCount ⟨N, transport ∘ old⟩ hit : ℝ) : ℂ) *
        ∑ target : Fin t → P, ((∏ j, μ (target j) : ℝ) : ℂ) * F target ⟨N, transport ∘ old⟩ := by
  simp_rw [unrestricted_clean_output_symmetric source old seed transport eligible _ (hF _)]
  exact unrestricted_clean_event_complex_sum source old label seed transport hit μ ρ V eligible
    (fun target => F target ⟨N, transport ∘ old⟩)
end
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev FixedOrderedMemoryLabels {G : Type*} (P : G → Finset ℕ) (N : G → ℕ) :=
  (g : G) → Fin (N g) → P g
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev FixedOrderedResidues {G : Type*} {P : G → Finset ℕ} {N : G → ℕ}
    (p : FixedOrderedMemoryLabels P N) :=
  (g : G) → (j : Fin (N g)) → ZMod (p g j).val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fixedOrderedResidueDirection {G : Type*} {P : G → Finset ℕ} {N : G → ℕ}
    (p : FixedOrderedMemoryLabels P N) : ℤ →+ FixedOrderedResidues p where
  toFun Δ g j := Δ
  map_zero' := by funext g j; exact Int.cast_zero
  map_add' a b := by funext g j; exact Int.cast_add a b
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fixedOrderedResidueTranslate {G : Type*} {P : G → Finset ℕ} {N : G → ℕ}
    (p : FixedOrderedMemoryLabels P N) (r : FixedOrderedResidues p) (Δ : ℤ) :
    FixedOrderedResidues p := r + fixedOrderedResidueDirection p Δ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fixed_ordered_residue_translate_apply {G : Type*} {P : G → Finset ℕ}
    {N : G → ℕ} (p : FixedOrderedMemoryLabels P N) (r : FixedOrderedResidues p)
    (Δ : ℤ) (g : G) (j : Fin (N g)) :
    fixedOrderedResidueTranslate p r Δ g j = r g j + (Δ : ZMod (p g j).val) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def fixedOrderedResidueMemory {G : Type*} {P : G → Finset ℕ} {N : G → ℕ}
    (p : FixedOrderedMemoryLabels P N) (r : FixedOrderedResidues p) (g : G) :
    FiniteOrderedTuple (UnrestrictedResidueParticle (fun q : P g => q.val)) :=
  ⟨N g, fun j => ⟨p g j, r g j⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fixed_ordered_residue_memory_transport_apply {G : Type*}
    {P : G → Finset ℕ} {N : G → ℕ}
    (p : FixedOrderedMemoryLabels P N) (r : FixedOrderedResidues p)
    (Δ : ℤ) (g : G) (j : Fin (N g)) :
    (fixedOrderedResidueMemory p (fixedOrderedResidueTranslate p r Δ) g).2 j =
      unrestrictedResidueTransport (fun q : P g => q.val) (-Δ)
        ((fixedOrderedResidueMemory p r g).2 j) := by
  simp only [fixedOrderedResidueMemory, fixed_ordered_residue_translate_apply,
    unrestrictedResidueTransport_apply, Int.cast_neg, sub_neg_eq_add]
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev RepeatedBigLists {G : Type*} (P : G → Finset ℕ) (J ell : ℕ) :=
  ∀ g, PhysicalSlots J ell → P g
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def repeatedBigUnshared {G : Type*} {J ell : ℕ}
    (C : G → Finset (Fin J)) (g : G) : PhysicalSlots J ell → Prop
  | Sum.inl j => j ∈ C g
  | Sum.inr _ => True
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev RepeatedBigFresh {G : Type*} (P : G → Finset ℕ) {J : ℕ}
    (C : G → Finset (Fin J)) (ell : ℕ) :=
  ∀ g, {s : PhysicalSlots J ell // repeatedBigUnshared C g s} → P g
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def repeatedBigSharedCompatible {G : Type*} {P : G → Finset ℕ} {J ell : ℕ}
    (C : G → Finset (Fin J)) (source target : RepeatedBigLists P J ell) : Prop :=
  ∀ g j, j ∉ C g → source g (Sum.inl j) = target g (Sum.inl j)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def repeatedBigFill {G : Type*} {P : G → Finset ℕ} {J ell : ℕ}
    (C : G → Finset (Fin J)) (source : RepeatedBigLists P J ell)
    (fresh : RepeatedBigFresh P C ell) : RepeatedBigLists P J ell := by
  classical
  exact fun g s => if h : repeatedBigUnshared C g s then fresh g ⟨s, h⟩ else source g s
section
variable
  {G : Type*}
  {P : G → Finset ℕ}
  {J ell : ℕ}
  (C : G → Finset (Fin J))
  (source : RepeatedBigLists P J ell)
  (fresh : RepeatedBigFresh P C ell)
include G P J ell C source fresh
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_fill_unshared  (g : G)
    (s : {s : PhysicalSlots J ell // repeatedBigUnshared C g s}) :
    repeatedBigFill C source fresh g s.val = fresh g s := by
  simp [repeatedBigFill, s.property]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_fill_shared  :
    repeatedBigSharedCompatible C source (repeatedBigFill C source fresh) := by
  intro g j hj
  simp [repeatedBigFill, repeatedBigUnshared, hj]
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def repeatedBigFreshEquiv {G : Type*} {P : G → Finset ℕ} {J ell : ℕ}
    (C : G → Finset (Fin J)) (source : RepeatedBigLists P J ell) :
    RepeatedBigFresh P C ell ≃
      {target : RepeatedBigLists P J ell // repeatedBigSharedCompatible C source target} where
  toFun fresh := ⟨repeatedBigFill C source fresh, repeated_big_fill_shared C source fresh⟩
  invFun target g s := target.val g s.val
  left_inv fresh := by
    funext g s
    exact repeated_big_fill_unshared C source fresh g s
  right_inv target := by
    apply Subtype.ext
    funext g s
    dsimp [repeatedBigFill]
    split_ifs with h
    · rfl
    · cases s with
      | inl j => exact target.property g j h
      | inr j => exact (h trivial).elim
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_target_sum {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (C : G → Finset (Fin J))
    (source : RepeatedBigLists P J ell) {A : Type*} [AddCommMonoid A]
    (F : RepeatedBigLists P J ell → A) :
    (∑ fresh : RepeatedBigFresh P C ell, F (repeatedBigFill C source fresh)) =
      ∑ target : RepeatedBigLists P J ell,
        if repeatedBigSharedCompatible C source target then F target else 0 := by
  classical
  calc
    _ = ∑ target : {target : RepeatedBigLists P J ell //
        repeatedBigSharedCompatible C source target}, F target.val :=
      (repeatedBigFreshEquiv C source).sum_comp (fun target => F target.val)
    _ = _ := by
      rw [← Finset.sum_filter]
      exact Finset.sum_subtype (p := fun target => repeatedBigSharedCompatible C source target)
        (Finset.univ.filter (fun target => repeatedBigSharedCompatible C source target))
        (fun _ => by simp) F |>.symm
end
section
open Finset
end
section
open scoped BigOperators InnerProductSpace
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_gram_row_norm_sq {X E : Type*} [Fintype X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u : X → E) (c : X → ℂ) {B : ℝ}
    (hrow : ∀ i, (∑ j, ‖inner ℂ (u i) (u j)‖) ≤ B) :
    ‖∑ i, c i • u i‖ ^ 2 ≤ B * ∑ i, ‖c i‖ ^ 2 := by
  classical
  have he : ‖∑ i, c i • u i‖ ^ 2 =
      ∑ i, ∑ j, (inner ℂ (c i • u i) (c j • u j)).re := by
    rw [norm_sq_eq_re_inner (𝕜 := ℂ)]
    change (inner ℂ (∑ i, c i • u i) (∑ i, c i • u i)).re = _
    simp only [sum_inner, inner_sum, Complex.re_sum]
    exact Finset.sum_comm
  have hp (i j : X) : 2 * (inner ℂ (c i • u i) (c j • u j)).re ≤
      ‖c i‖ ^ 2 * ‖inner ℂ (u i) (u j)‖ + ‖c j‖ ^ 2 * ‖inner ℂ (u i) (u j)‖ := by
    have h := Complex.re_le_norm (inner ℂ (c i • u i) (c j • u j))
    have hn : ‖inner ℂ (c i • u i) (c j • u j)‖ =
        ‖c i‖ * ‖c j‖ * ‖inner ℂ (u i) (u j)‖ := by
      rw [inner_smul_left, inner_smul_right]
      simp only [norm_mul, Complex.norm_conj, mul_assoc]
    rw [hn] at h
    nlinarith [mul_nonneg (sq_nonneg (‖c i‖ - ‖c j‖))
      (norm_nonneg (inner ℂ (u i) (u j)))]
  have hs := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset X)) =>
    Finset.sum_le_sum (fun j (_ : j ∈ (Finset.univ : Finset X)) => hp i j))
  have hswap : (∑ i, ∑ j, ‖c j‖ ^ 2 * ‖inner ℂ (u i) (u j)‖) =
      ∑ i, ‖c i‖ ^ 2 * ∑ j, ‖inner ℂ (u i) (u j)‖ := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [norm_inner_symm (𝕜 := ℂ) (u j) (u i)]
  simp only [Finset.sum_add_distrib] at hs
  simp_rw [← Finset.mul_sum] at hs
  rw [hswap] at hs
  have hmid : ‖∑ i, c i • u i‖ ^ 2 ≤
      ∑ i, ‖c i‖ ^ 2 * ∑ j, ‖inner ℂ (u i) (u j)‖ := by
    rw [he]
    linarith
  calc
    _ ≤ ∑ i, ‖c i‖ ^ 2 * ∑ j, ‖inner ℂ (u i) (u j)‖ := hmid
    _ ≤ ∑ i, ‖c i‖ ^ 2 * B := Finset.sum_le_sum (fun i _ =>
      mul_le_mul_of_nonneg_left (hrow i) (sq_nonneg _))
    _ = _ := by rw [← Finset.sum_mul, mul_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_near_orthogonal_norm_sq {X E : Type*} [Fintype X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u : X → E) (c : X → ℂ) {ε : ℝ} (_hε : 0 ≤ ε)
    (hdiag : ∀ i, ‖u i‖ ^ 2 ≤ 1)
    (hoff : ∀ i j, i ≠ j → ‖inner ℂ (u i) (u j)‖ ≤ ε) :
    ‖∑ i, c i • u i‖ ^ 2 ≤
      (1 + (Fintype.card X - 1 : ℕ) * ε) * ∑ i, ‖c i‖ ^ 2 := by
  classical
  apply finite_gram_row_norm_sq u c
  intro i
  have hrow : (∑ j, ‖inner ℂ (u i) (u j)‖) ≤
      ∑ j : X, if j = i then 1 else ε := by
    apply Finset.sum_le_sum
    intro j _
    by_cases h : j = i
    · subst j
      have hn : inner ℂ (u i) (u i) = (‖u i‖ : ℂ) ^ 2 :=
        inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (u i)
      rw [hn, norm_pow, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (norm_nonneg _), if_pos rfl]
      exact hdiag i
    · simpa only [if_neg h] using hoff i j (Ne.symm h)
  refine hrow.trans_eq ?_
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
  simp only [if_true]
  rw [Finset.sum_congr rfl (fun j hj => if_neg (Finset.ne_of_mem_erase hj))]
  simp [Finset.card_erase_of_mem (Finset.mem_univ i), add_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_gram_row_analysis_sq {X E : Type*} [Fintype X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u : X → E) {B : ℝ} (hB : 0 ≤ B)
    (hrow : ∀ i, (∑ j, ‖inner ℂ (u i) (u j)‖) ≤ B) (f : E) :
    (∑ i, ‖inner ℂ (u i) f‖ ^ 2) ≤ B * ‖f‖ ^ 2 := by
  let energy : ℝ := ∑ i, ‖inner ℂ (u i) f‖ ^ 2
  let v : E := ∑ i, inner ℂ (u i) f • u i
  have he0 : 0 ≤ energy := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have he : (inner ℂ v f).re = energy := by
    dsimp [v, energy]
    rw [sum_inner]
    simp only [Complex.re_sum, inner_smul_left, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  have hn := finite_gram_row_norm_sq u (fun i => inner ℂ (u i) f) hrow
  change ‖v‖ ^ 2 ≤ B * energy at hn
  have he_le : energy ≤ ‖v‖ * ‖f‖ := by
    rw [← he]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hs : energy ^ 2 ≤ (B * energy) * ‖f‖ ^ 2 := by
    calc
      _ ≤ (‖v‖ * ‖f‖) ^ 2 := (sq_le_sq₀ he0 (by positivity)).mpr he_le
      _ = ‖v‖ ^ 2 * ‖f‖ ^ 2 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hn (sq_nonneg _)
  change energy ≤ B * ‖f‖ ^ 2
  rcases eq_or_lt_of_le he0 with heq | hpos
  · rw [← heq]
    positivity
  · nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_near_orthogonal_frame_sq {X E : Type*} [Fintype X]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (u : X → E) {ε : ℝ} (hε : 0 ≤ ε)
    (hdiag : ∀ i, ‖u i‖ ^ 2 ≤ 1)
    (hoff : ∀ i j, i ≠ j → ‖inner ℂ (u i) (u j)‖ ≤ ε) (f : E) :
    ‖∑ i, inner ℂ (u i) f • u i‖ ^ 2 ≤
      (1 + (Fintype.card X - 1 : ℕ) * ε) ^ 2 * ‖f‖ ^ 2 := by
  let B : ℝ := 1 + (Fintype.card X - 1 : ℕ) * ε
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hs (c : X → ℂ) : ‖∑ i, c i • u i‖ ^ 2 ≤ B * ∑ i, ‖c i‖ ^ 2 :=
    finite_near_orthogonal_norm_sq u c hε hdiag hoff
  let energy : ℝ := ∑ i, ‖inner ℂ (u i) f‖ ^ 2
  let v : E := ∑ i, inner ℂ (u i) f • u i
  have he0 : 0 ≤ energy := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
  have he : (inner ℂ v f).re = energy := by
    dsimp [v, energy]
    rw [sum_inner]
    simp only [Complex.re_sum, inner_smul_left, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.ofReal_re]
  have hn : ‖v‖ ^ 2 ≤ B * energy := hs _
  have he_le : energy ≤ ‖v‖ * ‖f‖ := by
    rw [← he]
    exact (Complex.re_le_norm _).trans (norm_inner_le_norm _ _)
  have hsquare : energy ^ 2 ≤ (B * energy) * ‖f‖ ^ 2 := by
    calc
      _ ≤ (‖v‖ * ‖f‖) ^ 2 := (sq_le_sq₀ he0 (by positivity)).mpr he_le
      _ = ‖v‖ ^ 2 * ‖f‖ ^ 2 := mul_pow _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_right hn (sq_nonneg _)
  have henergy : energy ≤ B * ‖f‖ ^ 2 := by
    rcases eq_or_lt_of_le he0 with heq | hpos
    · rw [← heq]; positivity
    · nlinarith
  change ‖v‖ ^ 2 ≤ B ^ 2 * ‖f‖ ^ 2
  calc
    _ ≤ B * energy := hn
    _ ≤ B * (B * ‖f‖ ^ 2) := mul_le_mul_of_nonneg_left henergy hB
    _ = _ := by ring
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_gated_weighted_cauchy {I : Type*} [Fintype I]
    (a gate w : I → ℝ) (phase f : I → ℂ)
    (ha : ∀ i, 0 ≤ a i) (hgate0 : ∀ i, 0 ≤ gate i) (hgate1 : ∀ i, gate i ≤ 1)
    (hw : ∀ i, 0 < w i) (hphase : ∀ i, ‖phase i‖ ≤ 1) :
    ‖∑ i, (a i : ℂ) * ((gate i : ℂ) * phase i) * f i‖ ^ 2 ≤
      (∑ i, a i * w i) * ∑ i, (a i * gate i) * ‖f i‖ ^ 2 / w i := by
  have hag (i : I) : 0 ≤ a i * gate i := mul_nonneg (ha i) (hgate0 i)
  have hnorm (i : I) : ‖((a i * gate i : ℝ) : ℂ)‖ = a i * gate i := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hag i)]
  have hc := complex_row_weighted_cauchy (univ : Finset I)
    (fun i => ((a i * gate i : ℝ) : ℂ)) (fun i => phase i * f i) w (fun i _ => hw i)
  simp_rw [hnorm] at hc
  have hrow : (∑ i, (a i * gate i) * w i) ≤ ∑ i, a i * w i := by
    apply sum_le_sum
    intro i hi
    exact mul_le_mul_of_nonneg_right
      (by simpa only [mul_one] using mul_le_mul_of_nonneg_left (hgate1 i) (ha i)) (hw i).le
  have hsquare : (∑ i, (a i * gate i) * ‖phase i * f i‖ ^ 2 / w i) ≤
      ∑ i, (a i * gate i) * ‖f i‖ ^ 2 / w i := by
    apply sum_le_sum
    intro i hi
    apply div_le_div_of_nonneg_right _ (hw i).le
    apply mul_le_mul_of_nonneg_left _ (hag i)
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mpr
    rw [norm_mul]
    simpa only [one_mul] using mul_le_mul_of_nonneg_right (hphase i) (norm_nonneg (f i))
  have hbound := hc.trans (mul_le_mul hrow hsquare
    (sum_nonneg fun i _ => div_nonneg (mul_nonneg (hag i) (sq_nonneg _)) (hw i).le)
    (sum_nonneg fun i _ => mul_nonneg (ha i) (hw i).le))
  simpa only [Complex.ofReal_mul, mul_assoc] using hbound
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def unrestrictedEdgeGatedSquareMass {P Z : Type*} [Fintype P] {t N : ℕ}
    (source : Fin t → P) (old : Fin N → Z) (label : Z → P)
    (seed : P → Z) (transport : Z → Z) (hit : Z → Prop) (μ : P → ℝ)
    (ρ V v : ℝ) (eligible : Finset (Fin N)) (B : ℕ)
    (gate : ∀ (_stores promotions : Finset (Fin t)),
      (promotions ↪ ↥eligible) → UnrestrictedFreshLabels P promotions → ℝ)
    (F : (Fin t → P) → FiniteOrderedTuple Z → ℂ) : ℝ :=
  ∑ stores : Finset (Fin t), ∑ promotions : Finset (Fin t),
    ∑ e : promotions ↪ ↥eligible, ∑ fresh : UnrestrictedFreshLabels P promotions,
      (unrestrictedEdgeEventMass source old seed transport hit μ ρ V stores promotions e fresh *
        gate stores promotions e fresh) *
        (if (unrestrictedEdgeOutput source old seed transport stores promotions e).1 ≤ B then
          ‖F (unrestrictedEdgeTarget old label promotions e fresh)
              (unrestrictedEdgeOutput source old seed transport stores promotions e)‖ ^ 2 /
            v ^ (unrestrictedEdgeOutput source old seed transport stores promotions e).1
        else 0)
section
variable
  {P Z : Type*}
  [sharedInstance1 : Fintype P]
  {t N : ℕ}
  (source : Fin t → P)
  (old : Fin N → Z)
  (label : Z → P)
  (seed : P → Z)
  (transport : Z → Z)
  (hit : Z → Prop)
  (μ : P → ℝ)
  {ρ V v : ℝ}
  (hρ : 0 ≤ ρ)
  (hV : 0 ≤ V)
include P Z sharedInstance1 t N source old label seed transport hit μ ρ V v hρ hV
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_edge_gated_square_mass_nonneg  (hv : 0 ≤ v)
    (hμ : ∀ p, 0 ≤ μ p) (eligible : Finset (Fin N)) (B : ℕ)
    (gate : ∀ (_stores promotions : Finset (Fin t)),
      (promotions ↪ ↥eligible) → UnrestrictedFreshLabels P promotions → ℝ)
    (hgate0 : ∀ stores promotions e fresh, 0 ≤ gate stores promotions e fresh)
    (F : (Fin t → P) → FiniteOrderedTuple Z → ℂ) :
    0 ≤ unrestrictedEdgeGatedSquareMass source old label seed transport hit μ
      ρ V v eligible B gate F := by
  apply sum_nonneg
  intro stores hs
  apply sum_nonneg
  intro promotions hp
  apply sum_nonneg
  intro e he
  apply sum_nonneg
  intro fresh hf
  apply mul_nonneg (mul_nonneg (unrestrictedEdgeEventMass_nonneg source old seed transport hit μ
    hρ hV hμ stores promotions e fresh) (hgate0 stores promotions e fresh))
  split_ifs
  · exact div_nonneg (sq_nonneg _) (pow_nonneg hv _)
  · exact le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_edge_action_gated_cauchy  (hv : 0 < v)
    (hμ : ∀ p, 0 ≤ μ p) (eligible : Finset (Fin N)) (B : ℕ)
    (gate : ∀ (_stores promotions : Finset (Fin t)),
      (promotions ↪ ↥eligible) → UnrestrictedFreshLabels P promotions → ℝ)
    (hgate0 : ∀ stores promotions e fresh, 0 ≤ gate stores promotions e fresh)
    (hgate1 : ∀ stores promotions e fresh, gate stores promotions e fresh ≤ 1)
    (phase : ∀ (_stores promotions : Finset (Fin t)),
      (promotions ↪ ↥eligible) → UnrestrictedFreshLabels P promotions → ℂ)
    (hphase : ∀ stores promotions e fresh, ‖phase stores promotions e fresh‖ ≤ 1)
    (F : (Fin t → P) → FiniteOrderedTuple Z → ℂ) :
    ‖unrestrictedEdgeAction source old label seed transport hit μ ρ V eligible B
        (fun stores promotions e fresh =>
          (gate stores promotions e fresh : ℂ) * phase stores promotions e fresh) F‖ ^ 2 ≤
      unrestrictedEdgeRowMass source old seed transport hit μ ρ V v eligible *
        unrestrictedEdgeGatedSquareMass source old label seed transport hit μ ρ V v eligible B gate F := by
  let Q := Σ stores : Finset (Fin t), Σ promotions : Finset (Fin t),
    (promotions ↪ ↥eligible) × UnrestrictedFreshLabels P promotions
  let mass : Q → ℝ := fun q =>
    unrestrictedEdgeEventMass source old seed transport hit μ ρ V q.1 q.2.1 q.2.2.1 q.2.2.2
  let gateQ : Q → ℝ := fun q => gate q.1 q.2.1 q.2.2.1 q.2.2.2
  let weight : Q → ℝ := fun q =>
    v ^ (unrestrictedEdgeOutput source old seed transport q.1 q.2.1 q.2.2.1).1
  let phaseQ : Q → ℂ := fun q => phase q.1 q.2.1 q.2.2.1 q.2.2.2
  let value : Q → ℂ := fun q =>
    if (unrestrictedEdgeOutput source old seed transport q.1 q.2.1 q.2.2.1).1 ≤ B then
      F (unrestrictedEdgeTarget old label q.2.1 q.2.2.1 q.2.2.2)
        (unrestrictedEdgeOutput source old seed transport q.1 q.2.1 q.2.2.1) else 0
  have hc := finite_gated_weighted_cauchy mass gateQ weight phaseQ value
    (fun q => unrestrictedEdgeEventMass_nonneg source old seed transport hit μ hρ hV hμ
      q.1 q.2.1 q.2.2.1 q.2.2.2)
    (fun q => hgate0 q.1 q.2.1 q.2.2.1 q.2.2.2)
    (fun q => hgate1 q.1 q.2.1 q.2.2.1 q.2.2.2) (fun _ => pow_pos hv _)
    (fun q => hphase q.1 q.2.1 q.2.2.1 q.2.2.2)
  have hsquare : (∑ q : Q, (mass q * gateQ q) * ‖value q‖ ^ 2 / weight q) =
      unrestrictedEdgeGatedSquareMass source old label seed transport hit μ ρ V v eligible B gate F := by
    simp only [Q, Fintype.sum_sigma, Fintype.sum_prod_type, mass, gateQ, value, weight,
      unrestrictedEdgeGatedSquareMass]
    apply sum_congr rfl
    intro stores hs
    apply sum_congr rfl
    intro promotions hp
    apply sum_congr rfl
    intro e he
    apply sum_congr rfl
    intro fresh hf
    split_ifs <;> simp [mul_div_assoc]
  rw [hsquare] at hc
  simpa only [Q, Fintype.sum_sigma, Fintype.sum_prod_type, mass, gateQ, weight, phaseQ, value,
    unrestrictedEdgeAction, unrestrictedEdgeRowMass, unrestrictedEdgeChoiceRowMass] using hc
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def unrestrictedResidueEdgeSquareMass {P : Type*} [Fintype P] {t N : ℕ}
    (n : P → ℕ) (Δ D : ℤ) (source : Fin t → P)
    (old : Fin N → UnrestrictedResidueParticle n) (μ : P → ℝ)
    (ρ V v : ℝ) (B : ℕ)
    (F : (Fin t → P) → FiniteOrderedTuple (UnrestrictedResidueParticle n) → ℂ) : ℝ :=
  unrestrictedEdgeGatedSquareMass source old Sigma.fst (unrestrictedResidueSeed n)
    (unrestrictedResidueTransport n Δ) unrestrictedResidueHit μ ρ V v
    (unrestrictedResidueEligible n Δ D old) B
    (fun stores _ _ _ => if unrestrictedResidueStorageAllowed n D source stores then 1 else 0) F
section
variable
  {P : Type*}
  [sharedInstance1 : Fintype P]
  {t N : ℕ}
  (n : P → ℕ)
  (Δ D : ℤ)
  (source : Fin t → P)
  (old : Fin N → UnrestrictedResidueParticle n)
  (μ : P → ℝ)
include P sharedInstance1 t N n Δ D source old μ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_residue_edge_weighted_cauchy
    {ρ V v : ℝ} (hρ : 0 ≤ ρ) (hV : 0 ≤ V) (hv : 0 < v)
    (hμ : ∀ p, 0 ≤ μ p) (B : ℕ)
    (phase : ∀ (_stores promotions : Finset (Fin t)),
      (promotions ↪ ↥(unrestrictedResidueEligible n Δ D old)) →
        UnrestrictedFreshLabels P promotions → ℂ)
    (hphase : ∀ stores promotions e fresh, ‖phase stores promotions e fresh‖ ≤ 1)
    (F : (Fin t → P) → FiniteOrderedTuple (UnrestrictedResidueParticle n) → ℂ) :
    ‖unrestrictedResidueEdgeAction n Δ D source old μ ρ V B phase F‖ ^ 2 ≤
      unrestrictedEdgeRowMass source old (unrestrictedResidueSeed n)
        (unrestrictedResidueTransport n Δ) unrestrictedResidueHit μ ρ V v
        (unrestrictedResidueEligible n Δ D old) *
          unrestrictedResidueEdgeSquareMass n Δ D source old μ ρ V v B F := by
  have hc := unrestricted_edge_action_gated_cauchy source old Sigma.fst
    (unrestrictedResidueSeed n) (unrestrictedResidueTransport n Δ) unrestrictedResidueHit μ
    hρ hV hv hμ (unrestrictedResidueEligible n Δ D old) B
    (fun stores _ _ _ => if unrestrictedResidueStorageAllowed n D source stores then 1 else 0)
    (by intros; split_ifs <;> norm_num) (by intros; split_ifs <;> norm_num) phase hphase F
  have hgate stores promotions e fresh :
      ((if unrestrictedResidueStorageAllowed n D source stores then 1 else 0 : ℝ) : ℂ) *
        phase stores promotions e fresh =
      if unrestrictedResidueStorageAllowed n D source stores then phase stores promotions e fresh
        else 0 := by
    split_ifs <;> simp
  simpa only [hgate, unrestrictedResidueEdgeAction, unrestrictedResidueEdgeSquareMass] using hc
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_residue_edge_sq_le_row_bound
    {ρ V v vmin : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hv : 1 < v)
    (hvmin : 0 < vmin) (hV : vmin ≤ V) (hμ : ∀ p, 0 ≤ μ p)
    (hmass : ∑ p, μ p ≤ 2) (B T : ℕ) (ht : t ≤ T)
    (phase : ∀ (_stores promotions : Finset (Fin t)),
      (promotions ↪ ↥(unrestrictedResidueEligible n Δ D old)) →
        UnrestrictedFreshLabels P promotions → ℂ)
    (hphase : ∀ stores promotions e fresh, ‖phase stores promotions e fresh‖ ≤ 1)
    (F : (Fin t → P) → FiniteOrderedTuple (UnrestrictedResidueParticle n) → ℂ) :
    ‖unrestrictedResidueEdgeAction n Δ D source old μ ρ V B phase F‖ ^ 2 ≤
      (v ^ N * unrestrictedEdgeRowBound ρ v vmin T) *
        unrestrictedResidueEdgeSquareMass n Δ D source old μ ρ V v B F := by
  have hv0 : 0 < v := zero_lt_one.trans hv
  have hV0 : 0 ≤ V := (hvmin.trans_le hV).le
  exact (unrestricted_residue_edge_weighted_cauchy n Δ D source old μ hρ0.le hV0 hv0
    hμ B phase hphase F).trans (mul_le_mul_of_nonneg_right
      (unrestricted_edge_row_mass_le source old (unrestrictedResidueSeed n)
        (unrestrictedResidueTransport n Δ) unrestrictedResidueHit μ hρ0 hρ1 hv hvmin hV
        hμ hmass (unrestrictedResidueEligible n Δ D old)
        (unrestrictedResidueEligible_translated_hit n Δ D old) T ht)
      (unrestricted_edge_gated_square_mass_nonneg source old Sigma.fst (unrestrictedResidueSeed n)
        (unrestrictedResidueTransport n Δ) unrestrictedResidueHit μ hρ0.le hV0 hv0.le hμ
        (unrestrictedResidueEligible n Δ D old) B _
        (by intros; split_ifs <;> norm_num) F))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_residue_square_mass_eq_action
    (ρ V v : ℝ) (B : ℕ)
    (F : (Fin t → P) → FiniteOrderedTuple (UnrestrictedResidueParticle n) → ℂ) :
    (unrestrictedResidueEdgeSquareMass n Δ D source old μ ρ V v B F : ℂ) =
      unrestrictedResidueEdgeAction n Δ D source old μ ρ V B (fun _ _ _ _ => 1)
        (fun target memory => ((‖F target memory‖ ^ 2 / v ^ memory.1 : ℝ) : ℂ)) := by
  unfold unrestrictedResidueEdgeSquareMass unrestrictedEdgeGatedSquareMass
    unrestrictedResidueEdgeAction unrestrictedEdgeAction
  simp only [Complex.ofReal_sum]
  apply sum_congr rfl
  intro stores hs
  apply sum_congr rfl
  intro promotions hp
  apply sum_congr rfl
  intro e he
  apply sum_congr rfl
  intro fresh hf
  split_ifs <;> simp [Complex.ofReal_mul]
end
end
section
open Finset Classical
open scoped ComplexConjugate
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def unrestrictedCanonicalStitch {I P : Type*} [DecidableEq I]
    (S : Finset I) (s : Fin S.card → P) (d : UnrestrictedFreshLabels P S) : I → P :=
  unrestrictedTargetLabels S (fun i => s (S.equivFin i)) d
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_canonical_stored_tuple {P Z : Type*} {t : ℕ}
    (S : Finset (Fin t)) (s : Fin S.card → P)
    (d : UnrestrictedFreshLabels P S) (seed : P → Z) :
    unrestrictedStoredTuple (unrestrictedCanonicalStitch S s d) seed S = seed ∘ s := by
  funext i
  unfold unrestrictedStoredTuple retainedOrderedTuple unrestrictedCanonicalStitch
  simp only [Function.comp_apply, unrestrictedTargetLabels_promoted, Equiv.apply_symm_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_canonical_storage_allowed {P : Type*} {t : ℕ}
    (n : P → ℕ) (D : ℤ) (S : Finset (Fin t)) (s : Fin S.card → P)
    (d : UnrestrictedFreshLabels P S) :
    unrestrictedResidueStorageAllowed n D (unrestrictedCanonicalStitch S s d) S ↔
      ∀ i, ¬ (n (s i) : ℤ) ∣ D := by
  constructor
  · intro h i
    have hi := h (S.equivFin.symm i).val (S.equivFin.symm i).property
    simpa only [unrestrictedCanonicalStitch, unrestrictedTargetLabels_promoted,
      Equiv.apply_symm_apply] using hi
  · intro h i hi
    have hs := h (S.equivFin ⟨i, hi⟩)
    simpa only [unrestrictedCanonicalStitch, unrestrictedTargetLabels, dif_pos hi] using hs
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_canonical_active_sum {P E : Type*} [Fintype P]
    [AddCommMonoid E] [Module ℝ E] {t : ℕ}
    (μ : P → ℝ) (S : Finset (Fin t)) (F : (Fin t → P) → E) :
    (∑ source : Fin t → P, (∏ i, μ (source i)) • F source) =
      ∑ s : Fin S.card → P, ∑ d : UnrestrictedFreshLabels P S,
        ((∏ i, μ (s i)) * unrestrictedFreshWeight μ S d) •
          F (unrestrictedCanonicalStitch S s d) := by
  rw [unrestricted_active_sum_split μ S F]
  have hstore := unrestricted_store_sum_equivFin μ S
    (fun s : S → P => ∑ d : UnrestrictedFreshLabels P S,
      unrestrictedFreshWeight μ S d • F (unrestrictedTargetLabels S s d))
  simp_rw [smul_sum, smul_smul] at hstore
  exact hstore
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_canonical_choice_sum {P : Type*} [Fintype P] {t N : ℕ}
    (n : P → ℕ) (μ : P → ℝ) (Δ D : ℤ) (S T : Finset (Fin t))
    (s : Fin S.card → P) (d : UnrestrictedFreshLabels P S)
    (q : Fin N → UnrestrictedResidueParticle n)
    (F : (Fin t → P) → (Fin t → P) →
      FiniteOrderedTuple (UnrestrictedResidueParticle n) →
      FiniteOrderedTuple (UnrestrictedResidueParticle n) → ℂ) :
    (∑ e : T ↪ ↥(unrestrictedResidueEligible n Δ D q),
      ∑ f : UnrestrictedFreshLabels P T, (unrestrictedFreshWeight μ T f : ℂ) *
        if unrestrictedResidueStorageAllowed n D (unrestrictedCanonicalStitch S s d) S then
          F (unrestrictedCanonicalStitch S s d)
            (unrestrictedEdgeTarget q Sigma.fst T e f) ⟨N, q⟩
            (unrestrictedEdgeOutput (unrestrictedCanonicalStitch S s d) q
              (unrestrictedResidueSeed n) (unrestrictedResidueTransport n Δ) S T e)
        else 0) =
    ∑ e : Fin T.card ↪ ↥(unrestrictedResidueEligible n Δ D q),
      ∑ f : UnrestrictedFreshLabels P T, (unrestrictedFreshWeight μ T f : ℂ) *
        if ∀ i, ¬ (n (s i) : ℤ) ∣ D then
          F (unrestrictedCanonicalStitch S s d)
            (unrestrictedCanonicalStitch T (fun i => (q (e i).val).1) f) ⟨N, q⟩
            (unrestrictedEdgeMemory q (unrestrictedResidueTransport n Δ)
              (unrestrictedResidueSeed n ∘ s) e)
        else 0 := by
  simp only [unrestrictedEdgeTarget, unrestrictedEdgeOutput,
    unrestricted_canonical_stored_tuple, unrestricted_canonical_storage_allowed]
  exact unrestricted_promotion_slot_sum T (unrestrictedResidueEligible n Δ D q)
    q (unrestrictedResidueTransport n Δ) (unrestrictedResidueSeed n ∘ s)
    (fun p Y => ∑ f : UnrestrictedFreshLabels P T, (unrestrictedFreshWeight μ T f : ℂ) *
      if ∀ i, ¬ (n (s i) : ℤ) ∣ D then
        F (unrestrictedCanonicalStitch S s d)
          (unrestrictedTargetLabels T (fun i => (p i).1) f) ⟨N, q⟩ Y else 0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def unrestrictedFixedSlotPairing {P : Type*} [Fintype P]
    (n : P → ℕ) [∀ p, NeZero (n p)] (μ : P → ℝ) (Δ D : ℤ)
    (t N : ℕ) (S T : Finset (Fin t))
    (F : (Fin t → P) → (Fin t → P) →
      FiniteOrderedTuple (UnrestrictedResidueParticle n) →
      FiniteOrderedTuple (UnrestrictedResidueParticle n) → ℂ) : ℂ :=
  (∑ source : Fin t → P, ((∏ i, μ (source i) : ℝ) : ℂ) *
    ∑ q : Fin N → UnrestrictedResidueParticle n,
      ((∏ j, unrestrictedResidueWeight μ (q j) : ℝ) : ℂ) *
      ∑ e : T ↪ ↥(unrestrictedResidueEligible n Δ D q),
      ∑ f : UnrestrictedFreshLabels P T, (unrestrictedFreshWeight μ T f : ℂ) *
        if unrestrictedResidueStorageAllowed n D source S then
          F source (unrestrictedEdgeTarget q Sigma.fst T e f) ⟨N, q⟩
            (unrestrictedEdgeOutput source q (unrestrictedResidueSeed n)
              (unrestrictedResidueTransport n Δ) S T e)
        else 0) / ((N.factorial : ℝ) : ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_nested_sum_reorder {A B C E M : Type*} {D : C → Type*}
    [Fintype A] [Fintype B] [Fintype C] [∀ c, Fintype (D c)] [Fintype E]
    [AddCommMonoid M] (f : A → B → (c : C) → D c → E → M) :
    (∑ a, ∑ b, ∑ c, ∑ d : D c, ∑ e, f a b c d e) =
      ∑ b, ∑ e, ∑ c, ∑ d : D c, ∑ a, f a b c d e := by
  rw [sum_comm]
  apply sum_congr rfl
  intro b hb
  calc
    _ = ∑ c, ∑ a, ∑ d : D c, ∑ e, f a b c d e := sum_comm
    _ = ∑ c, ∑ d : D c, ∑ e, ∑ a, f a b c d e := by
      apply sum_congr rfl
      intro c hc
      rw [sum_comm]
      apply sum_congr rfl
      intro d hd
      rw [sum_comm]
    _ = ∑ c, ∑ e, ∑ d : D c, ∑ a, f a b c d e := by
      apply sum_congr rfl
      intro c hc
      rw [sum_comm]
    _ = _ := sum_comm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_fixed_slot_pairing_decompose {P : Type*} [Fintype P]
    (n : P → ℕ) [∀ p, NeZero (n p)] (μ : P → ℝ) (Δ D : ℤ)
    (t N : ℕ) (S T : Finset (Fin t))
    (F : (Fin t → P) → (Fin t → P) →
      FiniteOrderedTuple (UnrestrictedResidueParticle n) →
      FiniteOrderedTuple (UnrestrictedResidueParticle n) → ℂ) :
    unrestrictedFixedSlotPairing n μ Δ D t N S T F =
      ∑ d : UnrestrictedFreshLabels P S, ∑ f : UnrestrictedFreshLabels P T,
        ((unrestrictedFreshWeight μ S d * unrestrictedFreshWeight μ T f : ℝ) : ℂ) *
          unrestrictedOrderedTransferBlock n μ Δ D N T.card S.card
            (fun p s X Y => if ∀ i, ¬ (n (s i) : ℤ) ∣ D then
              F (unrestrictedCanonicalStitch S s d) (unrestrictedCanonicalStitch T p f) X Y
              else 0) := by
  unfold unrestrictedFixedSlotPairing
  have hs := unrestricted_canonical_active_sum μ S (fun source =>
    ∑ q : Fin N → UnrestrictedResidueParticle n,
      ((∏ j, unrestrictedResidueWeight μ (q j) : ℝ) : ℂ) *
      ∑ e : T ↪ ↥(unrestrictedResidueEligible n Δ D q),
      ∑ f : UnrestrictedFreshLabels P T, (unrestrictedFreshWeight μ T f : ℂ) *
        if unrestrictedResidueStorageAllowed n D source S then
          F source (unrestrictedEdgeTarget q Sigma.fst T e f) ⟨N, q⟩
            (unrestrictedEdgeOutput source q (unrestrictedResidueSeed n)
              (unrestrictedResidueTransport n Δ) S T e)
        else 0)
  simp only [Complex.real_smul] at hs
  rw [hs]
  simp_rw [unrestricted_canonical_choice_sum]
  unfold unrestrictedOrderedTransferBlock
  simp_rw [mul_sum, sum_div, mul_div_assoc]
  rw [unrestricted_nested_sum_reorder]
  apply sum_congr rfl
  intro d hd
  apply sum_congr rfl
  intro f hf
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro e he
  apply sum_congr rfl
  intro s hs
  push_cast
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_fixed_slot_pairing_reverse {P : Type*} [Fintype P]
    (n : P → ℕ) [∀ p, NeZero (n p)] (μ : P → ℝ) (Δ D : ℤ)
    (t k : ℕ) (S T : Finset (Fin t))
    (F : (Fin t → P) → (Fin t → P) →
      FiniteOrderedTuple (UnrestrictedResidueParticle n) →
      FiniteOrderedTuple (UnrestrictedResidueParticle n) → ℂ)
    (hX : ∀ source target Y, OrderedTupleSymmetric (fun X => F source target X Y))
    (hY : ∀ source target X, OrderedTupleSymmetric (fun Y => F source target X Y)) :
    unrestrictedFixedSlotPairing n μ Δ D t (k + T.card) S T F =
      unrestrictedFixedSlotPairing n μ (-Δ) D t (k + S.card) T S
        (fun target source Y X => F source target X Y) := by
  rw [unrestricted_fixed_slot_pairing_decompose, unrestricted_fixed_slot_pairing_decompose]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro d hd
  apply sum_congr rfl
  intro f hf
  rw [mul_comm (unrestrictedFreshWeight μ T f) (unrestrictedFreshWeight μ S d)]
  congr 1
  exact unrestricted_ordered_transfer_reverse n μ Δ D k T.card S.card
    (fun p s X Y => F (unrestrictedCanonicalStitch S s d) (unrestrictedCanonicalStitch T p f) X Y)
    (fun p s Y => hX _ _ Y) (fun p s X => hY _ _ X)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_fixed_slot_pairing_eq_zero_of_lt {P : Type*} [Fintype P]
    (n : P → ℕ) [∀ p, NeZero (n p)] (μ : P → ℝ) (Δ D : ℤ)
    (t N : ℕ) (S T : Finset (Fin t)) (hN : N < T.card)
    (F : (Fin t → P) → (Fin t → P) →
      FiniteOrderedTuple (UnrestrictedResidueParticle n) →
      FiniteOrderedTuple (UnrestrictedResidueParticle n) → ℂ) :
    unrestrictedFixedSlotPairing n μ Δ D t N S T F = 0 := by
  have hempty (q : Fin N → UnrestrictedResidueParticle n) :
      IsEmpty (T ↪ ↥(unrestrictedResidueEligible n Δ D q)) := by
    constructor
    intro e
    have hc : T.card ≤ N := by
      calc
        T.card = Fintype.card T := (Fintype.card_coe T).symm
        _ ≤ (unrestrictedResidueEligible n Δ D q).card := promotionSlots_card_le e
        _ ≤ (univ : Finset (Fin N)).card := card_le_card (subset_univ _)
        _ = N := by simp
    exact (Nat.not_le_of_gt hN) hc
  unfold unrestrictedFixedSlotPairing
  suffices hz : (∑ source : Fin t → P, ((∏ i, μ (source i) : ℝ) : ℂ) *
    ∑ q : Fin N → UnrestrictedResidueParticle n,
      ((∏ j, unrestrictedResidueWeight μ (q j) : ℝ) : ℂ) *
      ∑ e : T ↪ ↥(unrestrictedResidueEligible n Δ D q),
      ∑ f : UnrestrictedFreshLabels P T, (unrestrictedFreshWeight μ T f : ℂ) *
        if unrestrictedResidueStorageAllowed n D source S then
          F source (unrestrictedEdgeTarget q Sigma.fst T e f) ⟨N, q⟩
            (unrestrictedEdgeOutput source q (unrestrictedResidueSeed n)
              (unrestrictedResidueTransport n Δ) S T e)
        else 0) = 0 by rw [hz, zero_div]
  apply sum_eq_zero
  intro source hs
  apply mul_eq_zero_of_right
  apply sum_eq_zero
  intro q hq
  letI := hempty q
  simp [Fintype.sum_empty]
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded_ordered_state_smul_sum_range_first {P Z E : Type*}
    [Fintype P] [Fintype Z] [AddCommMonoid E] [Module ℝ E]
    (μ : P → ℝ) (ν : Z → ℝ) (t B : ℕ)
    (F : (Fin t → P) → FiniteOrderedTuple Z → E) :
    (∑ s : BoundedOrderedState P Z t B,
      boundedOrderedStateWeight μ ν s • F s.1 (boundedOrderedTupleToFinite s.2)) =
    ∑ N ∈ range (B + 1), (1 / (N.factorial : ℝ)) •
      ∑ active : Fin t → P, ∑ q : Fin N → Z,
        ((∏ i, μ (active i)) * ∏ j, ν (q j)) • F active ⟨N, q⟩ := by
  rw [bounded_ordered_state_smul_sum_range, sum_comm]
  apply sum_congr rfl
  intro N hN
  rw [smul_sum]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded_ordered_state_complex_sum_range_first {P Z : Type*}
    [Fintype P] [Fintype Z] (μ : P → ℝ) (ν : Z → ℝ) (t B : ℕ)
    (F : (Fin t → P) → FiniteOrderedTuple Z → ℂ) :
    (∑ s : BoundedOrderedState P Z t B,
      (boundedOrderedStateWeight μ ν s : ℂ) * F s.1 (boundedOrderedTupleToFinite s.2)) =
    ∑ N ∈ range (B + 1), ((1 / (N.factorial : ℝ) : ℝ) : ℂ) *
      ∑ active : Fin t → P, ∑ q : Fin N → Z,
        ((((∏ i, μ (active i)) * ∏ j, ν (q j)) : ℝ) : ℂ) * F active ⟨N, q⟩ := by
  simpa only [Complex.real_smul] using bounded_ordered_state_smul_sum_range_first μ ν t B F
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def BoundedOrderedSymmetric {P Z K : Type*} {t B : ℕ}
    (f : BoundedOrderedState P Z t B → K) : Prop :=
  ∀ (active : Fin t → P) (N : Fin (B + 1)) (q : Fin N.val → Z)
    (τ : Equiv.Perm (Fin N.val)),
    f (active, ⟨N, q ∘ τ⟩) = f (active, ⟨N, q⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def boundedOrderedZeroExtension {P Z K : Type*} [Zero K] {t B : ℕ}
    (f : BoundedOrderedState P Z t B → K) (active : Fin t → P)
    (q : FiniteOrderedTuple Z) : K :=
  if h : q.1 ≤ B then f (active, ⟨⟨q.1, Nat.lt_succ_of_le h⟩, q.2⟩) else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem boundedOrderedZeroExtension_of_le {P Z K : Type*} [Zero K] {t B : ℕ}
    (f : BoundedOrderedState P Z t B → K) (active : Fin t → P)
    (q : FiniteOrderedTuple Z) (h : q.1 ≤ B) :
    boundedOrderedZeroExtension f active q =
      f (active, ⟨⟨q.1, Nat.lt_succ_of_le h⟩, q.2⟩) := by
  simp only [boundedOrderedZeroExtension, dif_pos h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem boundedOrderedZeroExtension_apply {P Z K : Type*} [Zero K] {t B : ℕ}
    (f : BoundedOrderedState P Z t B → K) (s : BoundedOrderedState P Z t B) :
    boundedOrderedZeroExtension f s.1 (boundedOrderedTupleToFinite s.2) = f s := by
  rcases s with ⟨active, N, q⟩
  exact boundedOrderedZeroExtension_of_le f active ⟨N.val, q⟩ (Nat.le_of_lt_succ N.isLt)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem boundedOrderedZeroExtension_symmetric_iff {P Z K : Type*} [Zero K] {t B : ℕ}
    (f : BoundedOrderedState P Z t B → K) :
    (∀ active, OrderedTupleSymmetric (boundedOrderedZeroExtension f active)) ↔
      BoundedOrderedSymmetric f := by
  constructor
  · intro hf active N q τ
    have h := hf active N.val q τ
    change boundedOrderedZeroExtension f active
        (boundedOrderedTupleToFinite (⟨N, q ∘ τ⟩ : BoundedOrderedTuple Z B)) =
      boundedOrderedZeroExtension f active
        (boundedOrderedTupleToFinite (⟨N, q⟩ : BoundedOrderedTuple Z B)) at h
    exact (boundedOrderedZeroExtension_apply f (active, ⟨N, q ∘ τ⟩)).symm.trans
      (h.trans (boundedOrderedZeroExtension_apply f (active, ⟨N, q⟩)))
  · intro hf active N q τ
    by_cases hN : N ≤ B
    · simp only [boundedOrderedZeroExtension, dif_pos hN]
      exact hf active ⟨N, Nat.lt_succ_of_le hN⟩ q τ
    · simp only [boundedOrderedZeroExtension, dif_neg hN]
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem dyadic_slot_sum_midpoint_error {N J r : ℕ} (hJN : J ≤ N)
    {scale eps : ℝ} (hscale : 0 ≤ scale) (heps : 0 ≤ eps)
    (f : ℕ → Fin r → ℝ)
    (hprefix : ∀ j ∈ Icc 0 J, ∀ k,
      |f j k - (11/10 : ℝ) * scale / 2^j| ≤ eps * scale / 2^j)
    (htail : ∀ j ∈ Ioc J N, ∀ k,
      0 ≤ f j k ∧ f j k ≤ (6/5 : ℝ) * scale / 2^j) :
    |(∑ j ∈ Icc 0 N, ∑ k, f j k) - (11/5 : ℝ) * (r : ℝ) * scale| ≤
      2 * eps * (r : ℝ) * scale + (6/5 : ℝ) * (r : ℝ) * scale / 2^J := by
  have hp : ∀ j ∈ Icc 0 J,
      |(∑ k, f j k) - (11/10 : ℝ) * ((r : ℝ) * scale) / 2^j| ≤
        eps * ((r : ℝ) * scale) / 2^j := by
    intro j hj
    have hid : (∑ k, f j k) - (11/10 : ℝ) * ((r : ℝ) * scale) / 2^j =
        ∑ k, (f j k - (11/10 : ℝ) * scale / 2^j) := by
      rw [sum_sub_distrib]
      simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring
    rw [hid]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_sum (fun k _ => hprefix j hj k)).trans_eq ?_)
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have ht : ∀ j ∈ Ioc J N,
      0 ≤ (∑ k, f j k) ∧ (∑ k, f j k) ≤ (6/5 : ℝ) * ((r : ℝ) * scale) / 2^j := by
    intro j hj
    refine ⟨sum_nonneg (fun k _ => (htail j hj k).1), ?_⟩
    calc
      _ ≤ ∑ _k : Fin r, (6/5 : ℝ) * scale / 2^j := sum_le_sum (fun k _ => (htail j hj k).2)
      _ = _ := by
        simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have h := dyadic_sum_midpoint_error hJN (mul_nonneg (Nat.cast_nonneg r) hscale) heps
    (fun j => ∑ k, f j k) hp ht
  simpa only [mul_assoc] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_midpoint_error_small {N J r : ℕ} (hJN : J ≤ N)
    {c L eps : ℝ} (hcL : 0 ≤ c * L) (heps : 0 ≤ eps)
    (hcenter : (11/5 : ℝ) * (r : ℝ) * c = 1)
    (hepsr : eps * (r : ℝ) ≤ 1/400) (hJ : 1000 * (r : ℝ) ≤ 2^J)
    (f : ℕ → Fin r → ℝ)
    (hprefix : ∀ j ∈ Icc 0 J, ∀ k,
      |f j k - (11/10 : ℝ) * (c * L) / 2^j| ≤ eps * (c * L) / 2^j)
    (htail : ∀ j ∈ Ioc J N, ∀ k,
      0 ≤ f j k ∧ f j k ≤ (6/5 : ℝ) * (c * L) / 2^j) :
    |(∑ j ∈ Icc 0 N, ∑ k, f j k) - L| ≤ c * L / 100 := by
  have h := dyadic_slot_sum_midpoint_error hJN hcL heps f hprefix htail
  have hcenteq : (11/5 : ℝ) * (r : ℝ) * (c * L) = L := by nlinarith [congrArg (fun x : ℝ => x * L) hcenter]
  rw [hcenteq] at h
  have hp : 2 * eps * (r : ℝ) * (c * L) ≤ (1/200 : ℝ) * (c * L) := by
    have h := mul_le_mul_of_nonneg_right hepsr hcL
    nlinarith
  have ht : (6/5 : ℝ) * (r : ℝ) * (c * L) / 2^J ≤ (3/2500 : ℝ) * (c * L) := by
    apply (div_le_iff₀ (by positivity : (0 : ℝ) < 2^J)).mpr
    have hmul := mul_le_mul_of_nonneg_right hJ hcL
    nlinarith
  exact h.trans (by nlinarith)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_free_log_window_of_midpoint {c L total rest pLog : ℝ}
    (hmid : |total - L| ≤ c * L / 100)
    (hrest : rest = total - (11/10 : ℝ) * (c * L) + pLog)
    (hp0 : 0 ≤ pLog) (hp1 : pLog ≤ c * L / 100)
    (hlarge : Real.log 16 ≤ c * L / 20) :
    c * L ≤ L - rest ∧ L - rest + Real.log 16 ≤ (6/5 : ℝ) * c * L := by
  have hm := abs_le.mp hmid
  have hlog : 0 < Real.log 16 := Real.log_pos (by norm_num)
  constructor <;> nlinarith
end
section
end
section
open Finset
open scoped Classical
section
variable
  {P Z : Type*}
  [sharedInstance1 : Fintype P]
  {t N : ℕ}
  (source : Fin t → P)
  (old : Fin N → Z)
  (label : Z → P)
  (seed : P → Z)
  (transport : Z → Z)
  (hit : Z → Prop)
  (μ : P → ℝ)
  (ρ V : ℝ)
  (eligible : Finset (Fin N))
  (B : ℕ)
include P Z sharedInstance1 t N source old label seed transport hit μ ρ V eligible B
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_edge_action_clean_extract
    (θ : (Fin t → P) → ℂ) (F : (Fin t → P) → FiniteOrderedTuple Z → ℂ) :
    unrestrictedEdgeAction source old label seed transport hit μ ρ V eligible B
      (fun stores promotions e fresh =>
        if stores = ∅ ∧ promotions = ∅ then
          θ (unrestrictedEdgeTarget old label promotions e fresh) else 0) F =
      ∑ fresh : UnrestrictedFreshLabels P (∅ : Finset (Fin t)),
        (unrestrictedEdgeEventMass source old seed transport hit μ ρ V ∅ ∅
          (unrestrictedCleanPromotion t eligible) fresh : ℂ) *
        θ (unrestrictedEdgeTarget old label ∅ (unrestrictedCleanPromotion t eligible) fresh) *
        (if (unrestrictedEdgeOutput source old seed transport ∅ ∅
            (unrestrictedCleanPromotion t eligible)).1 ≤ B then
          F (unrestrictedEdgeTarget old label ∅ (unrestrictedCleanPromotion t eligible) fresh)
            (unrestrictedEdgeOutput source old seed transport ∅ ∅
              (unrestrictedCleanPromotion t eligible)) else 0) := by
  unfold unrestrictedEdgeAction
  rw [sum_eq_single ∅]
  · rw [sum_eq_single ∅]
    · rw [sum_eq_single (unrestrictedCleanPromotion t eligible)]
      · simp only [true_and, if_true]
      · intro e _ he
        exact (he (unrestricted_clean_promotion_unique eligible e)).elim
      · intro h
        exact (h (mem_univ _)).elim
    · intro promotions _ hp
      simp only [hp, and_false, if_false, mul_zero, zero_mul, sum_const_zero]
    · intro h
      exact (h (mem_univ _)).elim
  · intro stores _ hs
    simp only [hs, false_and, if_false, mul_zero, zero_mul, sum_const_zero]
  · intro h
    exact (h (mem_univ _)).elim
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_edge_action_clean_of_cutoff  (hB : ¬ N ≤ B)
    (θ : (Fin t → P) → ℂ) (F : (Fin t → P) → FiniteOrderedTuple Z → ℂ) :
    unrestrictedEdgeAction source old label seed transport hit μ ρ V eligible B
      (fun stores promotions e fresh =>
        if stores = ∅ ∧ promotions = ∅ then
          θ (unrestrictedEdgeTarget old label promotions e fresh) else 0) F = 0 := by
  rw [unrestricted_edge_action_clean_extract]
  simp only [unrestricted_clean_output_length, if_neg hB, mul_zero, sum_const_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_edge_action_clean
    (θ : (Fin t → P) → ℂ) (F : (Fin t → P) → FiniteOrderedTuple Z → ℂ)
    (hF : ∀ target, OrderedTupleSymmetric (F target)) :
    unrestrictedEdgeAction source old label seed transport hit μ ρ V eligible B
      (fun stores promotions e fresh =>
        if stores = ∅ ∧ promotions = ∅ then
          θ (unrestrictedEdgeTarget old label promotions e fresh) else 0) F =
      if N ≤ B then
        ((ρ ^ orderedPredicateCount ⟨N, old⟩ hit *
          ρ ^ orderedPredicateCount ⟨N, transport ∘ old⟩ hit : ℝ) : ℂ) *
          ∑ target : Fin t → P, ((∏ j, μ (target j) : ℝ) : ℂ) *
            θ target * F target ⟨N, transport ∘ old⟩
      else 0 := by
  by_cases hB : N ≤ B
  · rw [if_pos hB, unrestricted_edge_action_clean_extract]
    simp only [unrestricted_clean_output_length, if_pos hB]
    have hsym : ∀ target, OrderedTupleSymmetric (fun q => θ target * F target q) := by
      intro target n p e
      exact congrArg (fun z : ℂ => θ target * z) (hF target n p e)
    simpa only [mul_assoc] using unrestricted_clean_symmetric_continuation
      source old label seed transport hit μ ρ V eligible
      (fun target q => θ target * F target q) hsym
  · rw [if_neg hB]
    exact unrestricted_edge_action_clean_of_cutoff source old label seed transport hit μ ρ V
      eligible B hB θ F
end
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def repeatedBigActiveMass {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (b : ∀ g, P g → ℝ)
    (source : RepeatedBigLists P J ell) : ℝ :=
  ∏ g, ∏ s, tiltedPhysicalBirthLaw V g (b g) (source g s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def repeatedBigFreshMass {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (b : ∀ g, P g → ℝ)
    (C : G → Finset (Fin J)) (fresh : RepeatedBigFresh P C ell) : ℝ :=
  ∏ g, ∏ s, tiltedPhysicalBirthLaw V g (b g) (fresh g s)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def repeatedBigTargetMass {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (b : ∀ g, P g → ℝ)
    (C : G → Finset (Fin J)) (target : RepeatedBigLists P J ell) : ℝ :=
  ∏ g, ∏ s : {s : PhysicalSlots J ell // repeatedBigUnshared C g s},
    tiltedPhysicalBirthLaw V g (b g) (target g s.val)
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  {P : G → Finset ℕ}
  {J ell : ℕ}
  (V : G → ℝ)
  (b : ∀ g, P g → ℝ)
  (C : G → Finset (Fin J))
  (source : RepeatedBigLists P J ell)
include G sharedInstance1 P J ell V b C source
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_fill_mass
    (fresh : RepeatedBigFresh P C ell) :
    repeatedBigTargetMass V b C (repeatedBigFill C source fresh) =
      repeatedBigFreshMass V b C fresh := by
  unfold repeatedBigTargetMass repeatedBigFreshMass
  simp_rw [repeated_big_fill_unshared]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_weighted_target_sum
    (F : RepeatedBigLists P J ell → ℂ) :
    (∑ fresh : RepeatedBigFresh P C ell,
      (repeatedBigFreshMass V b C fresh : ℂ) * F (repeatedBigFill C source fresh)) =
      ∑ target : RepeatedBigLists P J ell, if repeatedBigSharedCompatible C source target
        then (repeatedBigTargetMass V b C target : ℂ) * F target else 0 := by
  have h := repeated_big_target_sum C source
    (fun target => (repeatedBigTargetMass V b C target : ℂ) * F target)
  simpa only [repeated_big_fill_mass] using h
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def repeatedBigAuxAvoids {G : Type*} {P : G → Finset ℕ} {J ell : ℕ}
    (C : G → Finset (Fin J)) (aux : PhysicalAuxLabels P C)
    (labels : RepeatedBigLists P J ell) : Prop :=
  ∀ g (j : C g) s, aux g j ≠ labels g s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def repeatedBigD {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (C : G → Finset (Fin J))
    (source : RepeatedBigLists P J ell) (aux : PhysicalAuxLabels P C) : ℕ :=
  ∏ g, ((∏ j ∈ univ \ C g, (source g (Sum.inl j)).val) *
    ∏ j : C g, (aux g j).val)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_D_eq_of_shared {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (C : G → Finset (Fin J))
    {source target : RepeatedBigLists P J ell}
    (h : repeatedBigSharedCompatible C source target) (aux : PhysicalAuxLabels P C) :
    repeatedBigD C source aux = repeatedBigD C target aux := by
  unfold repeatedBigD
  apply prod_congr rfl
  intro g _
  congr 1
  apply prod_congr rfl
  intro j hj
  rw [h g j (mem_sdiff.mp hj).2]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def repeatedBigKernel {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (b : ∀ g, P g → ℝ)
    (C : G → Finset (Fin J)) (ζ : ℝ)
    (K : RepeatedBigLists P J ell → RepeatedBigLists P J ell → PhysicalAuxLabels P C → ℂ)
    (aux : PhysicalAuxLabels P C) (source target : RepeatedBigLists P J ell) : ℂ := by
  classical
  exact if repeatedBigSharedCompatible C source target ∧
      repeatedBigAuxAvoids C aux source ∧ repeatedBigAuxAvoids C aux target then
    ((physicalAuxMass V C aux * repeatedBigTargetMass V b C target : ℝ) : ℂ) *
      K source target aux * physicalPhase ζ (repeatedBigD C source aux) else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_kernel_row {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (b : ∀ g, P g → ℝ)
    (C : G → Finset (Fin J)) (ζ : ℝ)
    (K : RepeatedBigLists P J ell → RepeatedBigLists P J ell → PhysicalAuxLabels P C → ℂ)
    (aux : PhysicalAuxLabels P C) (source : RepeatedBigLists P J ell)
    (F : RepeatedBigLists P J ell → ℂ) :
    (∑ fresh : RepeatedBigFresh P C ell,
      if repeatedBigAuxAvoids C aux source ∧
          repeatedBigAuxAvoids C aux (repeatedBigFill C source fresh) then
        ((physicalAuxMass V C aux * repeatedBigFreshMass V b C fresh : ℝ) : ℂ) *
          K source (repeatedBigFill C source fresh) aux *
          physicalPhase ζ (repeatedBigD C source aux) * F (repeatedBigFill C source fresh)
      else 0) =
      ∑ target : RepeatedBigLists P J ell, repeatedBigKernel V b C ζ K aux source target * F target := by
  have h := repeated_big_weighted_target_sum V b C source
    (fun target => if repeatedBigAuxAvoids C aux source ∧ repeatedBigAuxAvoids C aux target
      then (physicalAuxMass V C aux : ℂ) * K source target aux *
        physicalPhase ζ (repeatedBigD C source aux) * F target else 0)
  calc
    _ = _ := ?_
    _ = _ := h
    _ = _ := ?_
  · apply sum_congr rfl
    intro fresh _
    split_ifs <;> push_cast <;> ring
  · apply sum_congr rfl
    intro target _
    unfold repeatedBigKernel
    by_cases hs : repeatedBigSharedCompatible C source target
    · by_cases hb : repeatedBigAuxAvoids C aux source ∧ repeatedBigAuxAvoids C aux target
      · simp only [and_true, hs, hb, if_true]
        push_cast
        ring
      · simp [hs, hb]
    · simp [hs]
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev UnrestrictedBoundedPhase {P : Type*} (n : P → ℕ) (Δ D : ℤ) (t B : ℕ) :=
  ∀ s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B,
    ∀ (_stores promotions : Finset (Fin t)),
      (promotions ↪ ↥(unrestrictedResidueEligible n Δ D s.2.2)) →
        UnrestrictedFreshLabels P promotions → ℂ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def unrestrictedBoundedAction {P : Type*} [Fintype P]
    (n : P → ℕ) (Δ D : ℤ) (μ : P → ℝ) (ρ V : ℝ) (t B : ℕ)
    (phase : UnrestrictedBoundedPhase n Δ D t B)
    (F : (Fin t → P) → FiniteOrderedTuple (UnrestrictedResidueParticle n) → ℂ)
    (s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B) : ℂ :=
  unrestrictedResidueEdgeAction n Δ D s.1 s.2.2 μ ρ V B (phase s) F
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def unrestrictedBoundedPositive {P : Type*} [Fintype P]
    (n : P → ℕ) (Δ D : ℤ) (μ : P → ℝ) (ρ V : ℝ) (t B : ℕ)
    (F : (Fin t → P) → FiniteOrderedTuple (UnrestrictedResidueParticle n) → ℂ) :
    BoundedOrderedState P (UnrestrictedResidueParticle n) t B → ℂ :=
  unrestrictedBoundedAction n Δ D μ ρ V t B (fun _ _ _ _ _ => 1) F
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def unrestrictedBoundedReverse {P : Type*} [Fintype P]
    (n : P → ℕ) (Δ D : ℤ) (μ : P → ℝ) (ρ V : ℝ) (t B : ℕ)
    (F : (Fin t → P) → FiniteOrderedTuple (UnrestrictedResidueParticle n) → ℂ) :
    BoundedOrderedState P (UnrestrictedResidueParticle n) t B → ℂ :=
  unrestrictedBoundedAction n (-Δ) D μ ρ V t B
    (fun _ stores promotions _ _ => ((V ^ promotions.card / V ^ stores.card : ℝ) : ℂ)) F
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def UnrestrictedBoundedDuality {P : Type*} [Fintype P]
    (n : P → ℕ) [∀ p, NeZero (n p)] (Δ D : ℤ) (μ : P → ℝ) (ρ V : ℝ) (t B : ℕ) : Prop :=
  ∀ f g : (Fin t → P) → FiniteOrderedTuple (UnrestrictedResidueParticle n) → ℂ,
    (∀ active, OrderedTupleSymmetric (f active)) →
    (∀ active, OrderedTupleSymmetric (g active)) →
    (∑ s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B,
      (boundedOrderedStateWeight μ (unrestrictedResidueWeight μ) s : ℂ) *
        f s.1 (boundedOrderedTupleToFinite s.2) *
          unrestrictedBoundedPositive n Δ D μ ρ V t B g s) =
    ∑ s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B,
      (boundedOrderedStateWeight μ (unrestrictedResidueWeight μ) s : ℂ) *
        unrestrictedBoundedReverse n Δ D μ ρ V t B f s *
          g s.1 (boundedOrderedTupleToFinite s.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def unrestrictedMemoryWeightTest {P Z : Type*} {t : ℕ}
    (v : ℝ) (_active : Fin t → P) (q : FiniteOrderedTuple Z) : ℂ := (v ^ q.1 : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def unrestrictedDividedSquareTest {P Z : Type*} {t : ℕ}
    (v : ℝ) (F : (Fin t → P) → FiniteOrderedTuple Z → ℂ)
    (active : Fin t → P) (q : FiniteOrderedTuple Z) : ℂ :=
  ((‖F active q‖ ^ 2 / v ^ q.1 : ℝ) : ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestrictedMemoryWeightTest_symmetric {P Z : Type*} {t : ℕ}
    (v : ℝ) (active : Fin t → P) :
    OrderedTupleSymmetric (unrestrictedMemoryWeightTest (Z := Z) v active) := by
  intro N q e
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestrictedDividedSquareTest_symmetric {P Z : Type*} {t : ℕ}
    (v : ℝ) (F : (Fin t → P) → FiniteOrderedTuple Z → ℂ)
    (hF : ∀ active, OrderedTupleSymmetric (F active)) (active : Fin t → P) :
    OrderedTupleSymmetric (unrestrictedDividedSquareTest v F active) := by
  intro N q e
  unfold unrestrictedDividedSquareTest
  rw [hF active N q e]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_bounded_action_cauchy {P : Type*} [Fintype P]
    (n : P → ℕ) (Δ D : ℤ) (μ : P → ℝ)
    {ρ V v vmin : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hv : 1 < v)
    (hvmin : 0 < vmin) (hV : vmin ≤ V) (hμ : ∀ p, 0 ≤ μ p)
    (hmass : ∑ p, μ p ≤ 2) (t B T : ℕ) (ht : t ≤ T)
    (phase : UnrestrictedBoundedPhase n Δ D t B)
    (hphase : ∀ s stores promotions e fresh, ‖phase s stores promotions e fresh‖ ≤ 1)
    (F : (Fin t → P) → FiniteOrderedTuple (UnrestrictedResidueParticle n) → ℂ)
    (s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B) :
    ‖unrestrictedBoundedAction n Δ D μ ρ V t B phase F s‖ ^ 2 ≤
      unrestrictedEdgeRowBound ρ v vmin T * v ^ s.2.1.val *
        (unrestrictedBoundedPositive n Δ D μ ρ V t B
          (unrestrictedDividedSquareTest v F) s).re := by
  have hc := unrestricted_residue_edge_sq_le_row_bound n Δ D s.1 s.2.2 μ
    hρ0 hρ1 hv hvmin hV hμ hmass B T ht (phase s) (hphase s) F
  have heq := congrArg Complex.re
    (unrestricted_residue_square_mass_eq_action n Δ D s.1 s.2.2 μ ρ V v B F)
  have hsquare : unrestrictedResidueEdgeSquareMass n Δ D s.1 s.2.2 μ ρ V v B F =
      (unrestrictedBoundedPositive n Δ D μ ρ V t B
        (unrestrictedDividedSquareTest v F) s).re := by
    change unrestrictedResidueEdgeSquareMass n Δ D s.1 s.2.2 μ ρ V v B F =
      (unrestrictedResidueEdgeAction n Δ D s.1 s.2.2 μ ρ V B (fun _ _ _ _ => 1)
        (fun target memory => ((‖F target memory‖ ^ 2 / v ^ memory.1 : ℝ) : ℂ))).re
    simpa only [Complex.ofReal_re] using heq
  calc
    _ ≤ (v ^ s.2.1.val * unrestrictedEdgeRowBound ρ v vmin T) *
        unrestrictedResidueEdgeSquareMass n Δ D s.1 s.2.2 μ ρ V v B F := hc
    _ = _ := by rw [hsquare]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_bounded_reverse_weight_le {P : Type*} [Fintype P]
    (n : P → ℕ) (Δ D : ℤ) (μ : P → ℝ)
    {ρ V v vmin vmax : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hv : 1 < v)
    (hvmin : 0 < vmin) (hVlo : vmin ≤ V) (hVhi : V ≤ vmax)
    (hμ : ∀ p, 0 ≤ μ p) (hmass : ∑ p, μ p ≤ 2)
    (t B T : ℕ) (ht : t ≤ T)
    (s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B) :
    (unrestrictedBoundedReverse n Δ D μ ρ V t B (unrestrictedMemoryWeightTest v) s).re ≤
      (unrestrictedEdgeRowBound ρ v vmin T * unrestrictedEdgeReversalBound vmin vmax T) *
        v ^ s.2.1.val := by
  have hv0 : 0 ≤ v := (zero_lt_one.trans hv).le
  have hb := unrestricted_reverse_residue_edge_action_norm_le n (-Δ) D s.1 s.2.2 μ
    hρ0 hρ1 hv hvmin hVlo hVhi (C := 1) (by norm_num) hμ hmass B T ht
    (fun _ _ _ _ => 1) (by intros; norm_num) (unrestrictedMemoryWeightTest v)
    (by
      intro active memory _
      simp only [unrestrictedMemoryWeightTest, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg hv0 _), one_mul, le_refl])
  have hb' : ‖unrestrictedBoundedReverse n Δ D μ ρ V t B
      (unrestrictedMemoryWeightTest v) s‖ ≤
      (unrestrictedEdgeRowBound ρ v vmin T * unrestrictedEdgeReversalBound vmin vmax T) *
        v ^ s.2.1.val := by
    simpa only [unrestrictedBoundedReverse, unrestrictedBoundedAction, mul_one, one_mul,
      mul_assoc, mul_comm, mul_left_comm] using hb
  exact (Complex.re_le_norm _).trans hb'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_bounded_energy_le_of_duality {P : Type*} [Fintype P]
    (n : P → ℕ) [∀ p, NeZero (n p)] (Δ D : ℤ) (μ : P → ℝ)
    {ρ V v vmin vmax : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hv : 1 < v)
    (hvmin : 0 < vmin) (hVlo : vmin ≤ V) (hVhi : V ≤ vmax)
    (hμ : ∀ p, 0 ≤ μ p) (hmass : ∑ p, μ p ≤ 2)
    (t B T : ℕ) (ht : t ≤ T)
    (hduality : UnrestrictedBoundedDuality n Δ D μ ρ V t B)
    (phase : UnrestrictedBoundedPhase n Δ D t B)
    (hphase : ∀ s stores promotions e fresh, ‖phase s stores promotions e fresh‖ ≤ 1)
    (F : (Fin t → P) → FiniteOrderedTuple (UnrestrictedResidueParticle n) → ℂ)
    (hF : ∀ active, OrderedTupleSymmetric (F active)) :
    (∑ s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B,
      boundedOrderedStateWeight μ (unrestrictedResidueWeight μ) s *
        ‖unrestrictedBoundedAction n Δ D μ ρ V t B phase F s‖ ^ 2) ≤
    (unrestrictedEdgeRowBound ρ v vmin T) ^ 2 * unrestrictedEdgeReversalBound vmin vmax T *
      ∑ s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B,
        boundedOrderedStateWeight μ (unrestrictedResidueWeight μ) s *
          ‖F s.1 (boundedOrderedTupleToFinite s.2)‖ ^ 2 := by
  let S := BoundedOrderedState P (UnrestrictedResidueParticle n) t B
  let m : S → ℝ := boundedOrderedStateWeight μ (unrestrictedResidueWeight μ)
  let w : S → ℝ := fun s => v ^ s.2.1.val
  let A : S → ℂ := unrestrictedBoundedPositive n Δ D μ ρ V t B
    (unrestrictedDividedSquareTest v F)
  let E : S → ℂ := unrestrictedBoundedReverse n Δ D μ ρ V t B
    (unrestrictedMemoryWeightTest v)
  let R := unrestrictedEdgeRowBound ρ v vmin T
  let H := unrestrictedEdgeReversalBound vmin vmax T
  have hm : ∀ s, 0 ≤ m s := fun s =>
    boundedOrderedStateWeight_nonneg μ (unrestrictedResidueWeight μ) hμ
      (fun z => hμ z.1) s
  have hw : ∀ s, 0 < w s := fun s => pow_pos (zero_lt_one.trans hv) _
  have hR : 0 ≤ R := by
    unfold R unrestrictedEdgeRowBound unrestrictedEdgeChoiceBound
    have hd := unrestrictedEdgeDampingBound_nonneg (vmin := vmin) hρ1 T
    have hv0 := (zero_lt_one.trans hv).le
    positivity
  have hp := hduality (unrestrictedMemoryWeightTest v) (unrestrictedDividedSquareTest v F)
    (unrestrictedMemoryWeightTest_symmetric v) (unrestrictedDividedSquareTest_symmetric v F hF)
  change (∑ s : S, (m s : ℂ) * (w s : ℂ) * A s) =
    ∑ s : S, (m s : ℂ) * E s *
      ((‖F s.1 (boundedOrderedTupleToFinite s.2)‖ ^ 2 / w s : ℝ) : ℂ) at hp
  have h := finite_weighted_energy_of_complex_pairing m m w w A E
    (unrestrictedBoundedAction n Δ D μ ρ V t B phase F)
    (fun s => F s.1 (boundedOrderedTupleToFinite s.2)) (R := R) (C := R * H)
    hm hm hw hR
    (fun s => unrestricted_bounded_action_cauchy n Δ D μ hρ0 hρ1 hv hvmin hVlo
      hμ hmass t B T ht phase hphase F s) hp
    (fun s => unrestricted_bounded_reverse_weight_le n Δ D μ hρ0 hρ1 hv hvmin hVlo hVhi
      hμ hmass t B T ht s)
  calc
    _ ≤ R * (R * H) * ∑ s : S, m s * ‖F s.1 (boundedOrderedTupleToFinite s.2)‖ ^ 2 := h
    _ = _ := by dsimp only [R, H, m, S]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def unrestrictedBoundedOperator {P : Type*} [Fintype P]
    (n : P → ℕ) (Δ D : ℤ) (μ : P → ℝ) (ρ V : ℝ) (t B : ℕ)
    (phase : UnrestrictedBoundedPhase n Δ D t B)
    (f : BoundedOrderedState P (UnrestrictedResidueParticle n) t B → ℂ) :
    BoundedOrderedState P (UnrestrictedResidueParticle n) t B → ℂ :=
  unrestrictedBoundedAction n Δ D μ ρ V t B phase (boundedOrderedZeroExtension f)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_bounded_operator_energy_le_of_duality {P : Type*} [Fintype P]
    (n : P → ℕ) [∀ p, NeZero (n p)] (Δ D : ℤ) (μ : P → ℝ)
    {ρ V v vmin vmax : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hv : 1 < v)
    (hvmin : 0 < vmin) (hVlo : vmin ≤ V) (hVhi : V ≤ vmax)
    (hμ : ∀ p, 0 ≤ μ p) (hmass : ∑ p, μ p ≤ 2)
    (t B T : ℕ) (ht : t ≤ T)
    (hduality : UnrestrictedBoundedDuality n Δ D μ ρ V t B)
    (phase : UnrestrictedBoundedPhase n Δ D t B)
    (hphase : ∀ s stores promotions e fresh, ‖phase s stores promotions e fresh‖ ≤ 1)
    (f : BoundedOrderedState P (UnrestrictedResidueParticle n) t B → ℂ)
    (hf : BoundedOrderedSymmetric f) :
    (∑ s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B,
      boundedOrderedStateWeight μ (unrestrictedResidueWeight μ) s *
        ‖unrestrictedBoundedOperator n Δ D μ ρ V t B phase f s‖ ^ 2) ≤
    (unrestrictedEdgeRowBound ρ v vmin T) ^ 2 * unrestrictedEdgeReversalBound vmin vmax T *
      ∑ s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B,
        boundedOrderedStateWeight μ (unrestrictedResidueWeight μ) s * ‖f s‖ ^ 2 := by
  have h := unrestricted_bounded_energy_le_of_duality n Δ D μ hρ0 hρ1 hv hvmin hVlo hVhi
    hμ hmass t B T ht hduality phase hphase (boundedOrderedZeroExtension f)
    ((boundedOrderedZeroExtension_symmetric_iff f).mpr hf)
  simpa only [unrestrictedBoundedOperator, boundedOrderedZeroExtension_apply] using h
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_sum_pair_swap {A B C D M : Type*}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [AddCommMonoid M]
    (f : A → B → C → D → M) :
    (∑ a, ∑ b, ∑ c, ∑ d, f a b c d) = ∑ c, ∑ d, ∑ a, ∑ b, f a b c d := by
  calc
    _ = ∑ a, ∑ c, ∑ d, ∑ b, f a b c d := by
      apply sum_congr rfl
      intro a ha
      rw [sum_comm]
      apply sum_congr rfl
      intro c hc
      rw [sum_comm]
    _ = _ := by
      rw [sum_comm]
      apply sum_congr rfl
      intro c hc
      rw [sum_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def unrestrictedDampedPair {P : Type*} {t : ℕ} (n : P → ℕ)
    (ρ : ℝ)
    (F H : (Fin t → P) → FiniteOrderedTuple (UnrestrictedResidueParticle n) → ℂ)
    (source target : Fin t → P)
    (X Y : FiniteOrderedTuple (UnrestrictedResidueParticle n)) : ℂ :=
  ((ρ ^ orderedPredicateCount X unrestrictedResidueHit *
      ρ ^ orderedPredicateCount Y unrestrictedResidueHit : ℝ) : ℂ) * F source X * H target Y
section
variable
  {P : Type*}
  {t : ℕ}
  (n : P → ℕ)
  (ρ : ℝ)
  (F H : (Fin t → P) → FiniteOrderedTuple (UnrestrictedResidueParticle n) → ℂ)
include P t n ρ F H
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_damped_pair_source_symmetric
    (hF : ∀ source, OrderedTupleSymmetric (F source))
    (source target : Fin t → P) (Y : FiniteOrderedTuple (UnrestrictedResidueParticle n)) :
    OrderedTupleSymmetric (fun X => unrestrictedDampedPair n ρ F H source target X Y) := by
  intro N q e
  simp only [unrestrictedDampedPair, orderedPredicateCount_permutation, hF source N q e]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_damped_pair_target_symmetric
    (hH : ∀ target, OrderedTupleSymmetric (H target))
    (source target : Fin t → P) (X : FiniteOrderedTuple (UnrestrictedResidueParticle n)) :
    OrderedTupleSymmetric (fun Y => unrestrictedDampedPair n ρ F H source target X Y) := by
  intro N q e
  simp only [unrestrictedDampedPair, orderedPredicateCount_permutation, hH target N q e]
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_fixed_slot_output_cutoff {P : Type*} [Fintype P]
    (n : P → ℕ) [∀ p, NeZero (n p)] (μ : P → ℝ) (Δ D : ℤ)
    (t N B : ℕ) (S T : Finset (Fin t))
    (F : (Fin t → P) → (Fin t → P) →
      FiniteOrderedTuple (UnrestrictedResidueParticle n) →
      FiniteOrderedTuple (UnrestrictedResidueParticle n) → ℂ) :
    unrestrictedFixedSlotPairing n μ Δ D t N S T
        (fun source target X Y => if Y.1 ≤ B then F source target X Y else 0) =
      if N - T.card + S.card ≤ B then unrestrictedFixedSlotPairing n μ Δ D t N S T F else 0 := by
  unfold unrestrictedFixedSlotPairing
  simp only [unrestrictedEdgeOutput, unrestrictedEdgeMemory_length, Fintype.card_coe]
  split_ifs with h
  · rfl
  · simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def unrestrictedActionLevelPairing {P : Type*} [Fintype P]
    (n : P → ℕ) [∀ p, NeZero (n p)] (μ : P → ℝ) (Δ D : ℤ) (ρ V : ℝ)
    (t N B : ℕ)
    (F H : (Fin t → P) → FiniteOrderedTuple (UnrestrictedResidueParticle n) → ℂ) : ℂ :=
  (∑ source : Fin t → P, ((∏ i, μ (source i) : ℝ) : ℂ) *
    ∑ q : Fin N → UnrestrictedResidueParticle n,
      ((∏ j, unrestrictedResidueWeight μ (q j) : ℝ) : ℂ) * F source ⟨N, q⟩ *
        unrestrictedResidueEdgeAction n Δ D source q μ ρ V B
          (fun _ _ _ _ => 1) H) / ((N.factorial : ℝ) : ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_action_level_pairing_slots {P : Type*} [Fintype P]
    (n : P → ℕ) [∀ p, NeZero (n p)] (μ : P → ℝ) (Δ D : ℤ) (ρ V : ℝ)
    (t N B : ℕ)
    (F H : (Fin t → P) → FiniteOrderedTuple (UnrestrictedResidueParticle n) → ℂ) :
    unrestrictedActionLevelPairing n μ Δ D ρ V t N B F H =
      ∑ S : Finset (Fin t), ∑ T : Finset (Fin t), ((1 / V ^ T.card : ℝ) : ℂ) *
        unrestrictedFixedSlotPairing n μ Δ D t N S T
          (fun source target X Y => if Y.1 ≤ B then
            unrestrictedDampedPair n ρ F H source target X Y else 0) := by
  unfold unrestrictedActionLevelPairing unrestrictedResidueEdgeAction unrestrictedEdgeAction
  simp_rw [mul_sum, sum_div, mul_div_assoc]
  rw [unrestricted_sum_pair_swap]
  apply sum_congr rfl
  intro S hS
  apply sum_congr rfl
  intro T hT
  unfold unrestrictedFixedSlotPairing
  simp_rw [mul_sum, sum_div, mul_div_assoc]
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro source hs
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro e he
  apply sum_congr rfl
  intro f hf
  unfold unrestrictedEdgeEventMass unrestrictedDampedPair
  split_ifs <;> push_cast <;> ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_fixed_slot_bounded_reverse {P : Type*} [Fintype P]
    (n : P → ℕ) [∀ p, NeZero (n p)] (μ : P → ℝ) (Δ D : ℤ)
    (t Bsrc Btgt : ℕ) (S T : Finset (Fin t))
    (F : (Fin t → P) → (Fin t → P) →
      FiniteOrderedTuple (UnrestrictedResidueParticle n) →
      FiniteOrderedTuple (UnrestrictedResidueParticle n) → ℂ)
    (hX : ∀ source target Y, OrderedTupleSymmetric (fun X => F source target X Y))
    (hY : ∀ source target X, OrderedTupleSymmetric (fun Y => F source target X Y)) :
    (∑ N ∈ range (Bsrc + 1), unrestrictedFixedSlotPairing n μ Δ D t N S T
      (fun source target X Y => if Y.1 ≤ Btgt then F source target X Y else 0)) =
    ∑ M ∈ range (Btgt + 1), unrestrictedFixedSlotPairing n μ (-Δ) D t M T S
      (fun target source Y X => if X.1 ≤ Bsrc then F source target X Y else 0) := by
  simp_rw [unrestricted_fixed_slot_output_cutoff]
  exact unrestricted_paired_size_reindex
    (fun N => unrestrictedFixedSlotPairing n μ Δ D t N S T F)
    (fun M => unrestrictedFixedSlotPairing n μ (-Δ) D t M T S
      (fun target source Y X => F source target X Y))
    T.card S.card Bsrc Btgt
    (fun N hN => unrestricted_fixed_slot_pairing_eq_zero_of_lt n μ Δ D t N S T hN F)
    (fun M hM => unrestricted_fixed_slot_pairing_eq_zero_of_lt n μ (-Δ) D t M T S hM _)
    (fun k => unrestricted_fixed_slot_pairing_reverse n μ Δ D t k S T F hX hY)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def unrestrictedWeightedActionLevelPairing {P : Type*} [Fintype P]
    (n : P → ℕ) [∀ p, NeZero (n p)] (μ : P → ℝ) (Δ D : ℤ) (ρ V : ℝ)
    (t N B : ℕ) (w : Finset (Fin t) → Finset (Fin t) → ℂ)
    (F H : (Fin t → P) → FiniteOrderedTuple (UnrestrictedResidueParticle n) → ℂ) : ℂ :=
  (∑ source : Fin t → P, ((∏ i, μ (source i) : ℝ) : ℂ) *
    ∑ q : Fin N → UnrestrictedResidueParticle n,
      ((∏ j, unrestrictedResidueWeight μ (q j) : ℝ) : ℂ) * F source ⟨N, q⟩ *
        unrestrictedResidueEdgeAction n Δ D source q μ ρ V B
          (fun S T _ _ => w S T) H) / ((N.factorial : ℝ) : ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_weighted_action_level_pairing_slots {P : Type*} [Fintype P]
    (n : P → ℕ) [∀ p, NeZero (n p)] (μ : P → ℝ) (Δ D : ℤ) (ρ V : ℝ)
    (t N B : ℕ) (w : Finset (Fin t) → Finset (Fin t) → ℂ)
    (F H : (Fin t → P) → FiniteOrderedTuple (UnrestrictedResidueParticle n) → ℂ) :
    unrestrictedWeightedActionLevelPairing n μ Δ D ρ V t N B w F H =
      ∑ S : Finset (Fin t), ∑ T : Finset (Fin t), (w S T * ((1 / V ^ T.card : ℝ) : ℂ)) *
        unrestrictedFixedSlotPairing n μ Δ D t N S T
          (fun source target X Y => if Y.1 ≤ B then
            unrestrictedDampedPair n ρ F H source target X Y else 0) := by
  unfold unrestrictedWeightedActionLevelPairing unrestrictedResidueEdgeAction unrestrictedEdgeAction
  simp_rw [mul_sum, sum_div, mul_div_assoc]
  rw [unrestricted_sum_pair_swap]
  apply sum_congr rfl
  intro S hS
  apply sum_congr rfl
  intro T hT
  unfold unrestrictedFixedSlotPairing
  simp_rw [mul_sum, sum_div, mul_div_assoc]
  simp_rw [mul_sum]
  apply sum_congr rfl
  intro source hs
  apply sum_congr rfl
  intro q hq
  apply sum_congr rfl
  intro e he
  apply sum_congr rfl
  intro f hf
  unfold unrestrictedEdgeEventMass unrestrictedDampedPair
  split_ifs <;> push_cast <;> ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_three_sum_rotate {A B C M : Type*}
    [Fintype B] [Fintype C] [AddCommMonoid M] (S : Finset A) (f : A → B → C → M) :
    (∑ a ∈ S, ∑ b, ∑ c, f a b c) = ∑ b, ∑ c, ∑ a ∈ S, f a b c := by
  rw [sum_comm]
  apply sum_congr rfl
  intro b hb
  rw [sum_comm]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_bounded_action_pairing_reverse {P : Type*} [Fintype P]
    (n : P → ℕ) [∀ p, NeZero (n p)] (μ : P → ℝ) (Δ D : ℤ) (ρ : ℝ)
    {V : ℝ} (hV : V ≠ 0) (t Bsrc Btgt : ℕ)
    (F H : (Fin t → P) → FiniteOrderedTuple (UnrestrictedResidueParticle n) → ℂ)
    (hF : ∀ source, OrderedTupleSymmetric (F source))
    (hH : ∀ target, OrderedTupleSymmetric (H target)) :
    (∑ N ∈ range (Bsrc + 1), unrestrictedActionLevelPairing n μ Δ D ρ V t N Btgt F H) =
    ∑ M ∈ range (Btgt + 1), unrestrictedWeightedActionLevelPairing n μ (-Δ) D ρ V t M Bsrc
      (fun S T => ((V ^ T.card / V ^ S.card : ℝ) : ℂ)) H F := by
  simp_rw [unrestricted_action_level_pairing_slots,
    unrestricted_weighted_action_level_pairing_slots]
  rw [unrestricted_three_sum_rotate, unrestricted_three_sum_rotate]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro S hS
  apply sum_congr rfl
  intro T hT
  conv_lhs => rw [← mul_sum]
  conv_rhs => rw [← mul_sum]
  have hc : ((V ^ S.card / V ^ T.card : ℝ) : ℂ) * ((1 / V ^ S.card : ℝ) : ℂ) =
      ((1 / V ^ T.card : ℝ) : ℂ) := by
    rw [← Complex.ofReal_mul]
    congr 1
    field_simp
  conv_rhs => rw [hc]
  apply congrArg (fun z : ℂ => ((1 / V ^ T.card : ℝ) : ℂ) * z)
  have hreverse := unrestricted_fixed_slot_bounded_reverse n μ Δ D t Bsrc Btgt S T
    (unrestrictedDampedPair n ρ F H)
    (unrestricted_damped_pair_source_symmetric n ρ F H hF)
    (unrestricted_damped_pair_target_symmetric n ρ F H hH)
  refine hreverse.trans ?_
  apply sum_congr rfl
  intro M hM
  apply congrArg (unrestrictedFixedSlotPairing n μ (-Δ) D t M T S)
  funext target source Y X
  split_ifs
  · unfold unrestrictedDampedPair
    push_cast
    ring
  · rfl
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateQMaxIndex (c L : ℝ) : ℕ :=
  ⌊Real.log (c * L / (20 * Real.log L)) / Real.log 2⌋₊
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidateQIndices_eq_Icc (c L : ℝ) :
    candidateQIndices c L = Icc 0 (candidateQMaxIndex c L) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateFreeSlot (c L : ℝ) (r : ℕ) (hr : 0 < r) :
    (candidateQIndices c L) × Fin r :=
  (⟨0, by simp [candidateQIndices]⟩, ⟨0, hr⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_free_slot_eq_iff (c L : ℝ) (r : ℕ) (hr : 0 < r)
    (slot : (candidateQIndices c L) × Fin r) :
    slot = candidateFreeSlot c L r hr ↔ slot.1.val = 0 ∧ slot.2.val = 0 := by
  simp only [candidateFreeSlot, Prod.ext_iff, Subtype.ext_iff, Fin.ext_iff]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateCompletedLogArray (c L : ℝ) (r : ℕ) (hr : 0 < r)
    (x : (candidateQIndices c L) × Fin r → ℕ) (j : ℕ) (k : Fin r) : ℝ := by
  classical
  exact if hj : j ∈ candidateQIndices c L then
    completedSlotLog x (candidateFreeSlot c L r hr) ((11/10 : ℝ) * (c * L)) (⟨j, hj⟩, k)
  else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_completed_log_array_sum (c L : ℝ) (r : ℕ) (hr : 0 < r)
    (x : (candidateQIndices c L) × Fin r → ℕ) :
    (∑ j ∈ Icc 0 (candidateQMaxIndex c L), ∑ k, candidateCompletedLogArray c L r hr x j k) =
      ∑ slot, completedSlotLog x (candidateFreeSlot c L r hr) ((11/10 : ℝ) * (c * L)) slot := by
  classical
  rw [← candidateQIndices_eq_Icc]
  rw [← Finset.sum_coe_sort (candidateQIndices c L)
    (fun j => ∑ k, candidateCompletedLogArray c L r hr x j k)]
  rw [Fintype.sum_prod_type]
  apply sum_congr rfl
  intro j _
  apply sum_congr rfl
  intro k _
  simp only [candidateCompletedLogArray, dif_pos j.property]
section
variable
  {c L eps : ℝ}
  {r jStar J : ℕ}
  (hr : 0 < r)
include c L eps r jStar J hr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_completed_log_array_prefix  (heps : 0 ≤ eps) (hcL : 0 ≤ c * L)
    (hJN : J ≤ candidateQMaxIndex c L)
    (x : (candidateQIndices c L) × Fin r → ℕ)
    (hx : ∀ slot, x slot ∈ candidatePrefixChoices c L eps r jStar J slot) :
    ∀ j ∈ Icc 0 J, ∀ k,
      |candidateCompletedLogArray c L r hr x j k - (11/10 : ℝ) * (c * L) / 2^j| ≤
        eps * (c * L) / 2^j := by
  classical
  intro j hj k
  have hjmem : j ∈ candidateQIndices c L := mem_Icc.mpr
    ⟨Nat.zero_le _, (mem_Icc.mp hj).2.trans hJN⟩
  rw [candidateCompletedLogArray, dif_pos hjmem]
  unfold completedSlotLog
  split_ifs with hfree
  · have hzero : j = 0 := ((candidate_free_slot_eq_iff c L r hr (⟨j, hjmem⟩, k)).mp hfree).1
    subst j
    simp only [pow_zero, div_one, sub_self, abs_zero]
    exact mul_nonneg heps hcL
  · exact candidate_prefix_slot_log_deviation (⟨j, hjmem⟩, k) (mem_Icc.mp hj).2
      (fun h => hfree ((candidate_free_slot_eq_iff c L r hr (⟨j, hjmem⟩, k)).mpr h)) (hx _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_completed_log_array_tail  (hcL : 0 ≤ c * L) (heps : eps ≤ 1/10) (hJ : J < jStar)
    (x : (candidateQIndices c L) × Fin r → ℕ)
    (hx : ∀ slot, x slot ∈ candidatePrefixChoices c L eps r jStar J slot) :
    ∀ j ∈ Ioc J (candidateQMaxIndex c L), ∀ k,
      0 ≤ candidateCompletedLogArray c L r hr x j k ∧
        candidateCompletedLogArray c L r hr x j k ≤ (6/5 : ℝ) * (c * L) / 2^j := by
  classical
  intro j hj k
  have hjmem : j ∈ candidateQIndices c L := mem_Icc.mpr ⟨Nat.zero_le _, (mem_Ioc.mp hj).2⟩
  have hfree : (⟨j, hjmem⟩, k) ≠ candidateFreeSlot c L r hr := by
    intro h
    have hz : j = 0 := ((candidate_free_slot_eq_iff c L r hr (⟨j, hjmem⟩, k)).mp h).1
    have hJj := (mem_Ioc.mp hj).1
    omega
  rw [candidateCompletedLogArray, dif_pos hjmem, completedSlotLog, if_neg hfree]
  exact candidate_prefix_slot_log_bounds hcL heps hJ (⟨j, hjmem⟩, k) (hx _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_completed_midpoint_error  (hcL : 0 ≤ c * L) (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1/10)
    (hJN : J ≤ candidateQMaxIndex c L) (hJstar : J < jStar)
    (hcenter : (11/5 : ℝ) * (r : ℝ) * c = 1)
    (hepsr : eps * (r : ℝ) ≤ 1/400) (hJ : 1000 * (r : ℝ) ≤ 2^J)
    (x : (candidateQIndices c L) × Fin r → ℕ)
    (hx : ∀ slot, x slot ∈ candidatePrefixChoices c L eps r jStar J slot) :
    |(∑ slot, completedSlotLog x (candidateFreeSlot c L r hr) ((11/10 : ℝ) * (c * L)) slot) - L| ≤
      c * L / 100 := by
  rw [← candidate_completed_log_array_sum]
  exact candidate_midpoint_error_small hJN hcL heps0 hcenter hepsr hJ _
    (candidate_completed_log_array_prefix hr heps0 hcL hJN x hx)
    (candidate_completed_log_array_tail hr hcL heps1 hJstar x hx)
end
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_residue_edge_action_clean {P : Type*} [Fintype P] {t N : ℕ}
    (n : P → ℕ) (Δ D : ℤ) (source : Fin t → P)
    (old : Fin N → UnrestrictedResidueParticle n) (μ : P → ℝ)
    (ρ V : ℝ) (B : ℕ) (θ : (Fin t → P) → ℂ)
    (F : (Fin t → P) → FiniteOrderedTuple (UnrestrictedResidueParticle n) → ℂ)
    (hF : ∀ target, OrderedTupleSymmetric (F target)) :
    unrestrictedResidueEdgeAction n Δ D source old μ ρ V B
      (fun stores promotions e fresh =>
        if stores = ∅ ∧ promotions = ∅ then
          θ (unrestrictedEdgeTarget old Sigma.fst promotions e fresh) else 0) F =
      if N ≤ B then
        ((ρ ^ orderedPredicateCount ⟨N, old⟩ unrestrictedResidueHit *
          ρ ^ orderedPredicateCount ⟨N, unrestrictedResidueTransport n Δ ∘ old⟩
            unrestrictedResidueHit : ℝ) : ℂ) *
          ∑ target : Fin t → P, ((∏ j, μ (target j) : ℝ) : ℂ) *
            θ target * F target ⟨N, unrestrictedResidueTransport n Δ ∘ old⟩
      else 0 := by
  unfold unrestrictedResidueEdgeAction
  have hmask :
      (fun (stores promotions : Finset (Fin t))
        (e : promotions ↪ unrestrictedResidueEligible n Δ D old)
        (fresh : UnrestrictedFreshLabels P promotions) =>
        if unrestrictedResidueStorageAllowed n D source stores then
          (if stores = ∅ ∧ promotions = ∅ then
            θ (unrestrictedEdgeTarget old Sigma.fst promotions e fresh) else 0) else 0) =
      (fun (stores promotions : Finset (Fin t))
        (e : promotions ↪ unrestrictedResidueEligible n Δ D old)
        (fresh : UnrestrictedFreshLabels P promotions) =>
        if stores = ∅ ∧ promotions = ∅ then
          θ (unrestrictedEdgeTarget old Sigma.fst promotions e fresh) else 0) := by
    funext stores promotions e fresh
    by_cases hs : stores = ∅
    · subst stores
      have hallowed : unrestrictedResidueStorageAllowed n D source ∅ := by
        intro i hi
        exact (notMem_empty i hi).elim
      rw [if_pos hallowed]
    · simp only [hs, false_and, if_false, ite_self]
  rw [hmask]
  exact unrestricted_edge_action_clean source old Sigma.fst (unrestrictedResidueSeed n)
    (unrestrictedResidueTransport n Δ) unrestrictedResidueHit μ ρ V
    (unrestrictedResidueEligible n Δ D old) B θ F hF
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded_ordered_pairing_levels {P Z : Type*} [Fintype P] [Fintype Z]
    (μ : P → ℝ) (ν : Z → ℝ) (t B : ℕ)
    (F G : (Fin t → P) → FiniteOrderedTuple Z → ℂ) :
    (∑ s : BoundedOrderedState P Z t B,
      (boundedOrderedStateWeight μ ν s : ℂ) * F s.1 (boundedOrderedTupleToFinite s.2) *
        G s.1 (boundedOrderedTupleToFinite s.2)) =
    ∑ N ∈ range (B + 1),
      (∑ active : Fin t → P, ((∏ i, μ (active i) : ℝ) : ℂ) *
        ∑ q : Fin N → Z, ((∏ j, ν (q j) : ℝ) : ℂ) * F active ⟨N, q⟩ * G active ⟨N, q⟩) /
          ((N.factorial : ℝ) : ℂ) := by
  calc
    _ = ∑ s : BoundedOrderedState P Z t B,
        (boundedOrderedStateWeight μ ν s : ℂ) *
          (F s.1 (boundedOrderedTupleToFinite s.2) * G s.1 (boundedOrderedTupleToFinite s.2)) := by
      apply sum_congr rfl
      intro s hs
      ring
    _ = _ := by
      rw [bounded_ordered_state_complex_sum_range_first μ ν t B (fun a q => F a q * G a q)]
      apply sum_congr rfl
      intro N hN
      simp_rw [mul_sum, sum_div]
      apply sum_congr rfl
      intro active ha
      apply sum_congr rfl
      intro q hq
      push_cast
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_bounded_duality {P : Type*} [Fintype P]
    (n : P → ℕ) [∀ p, NeZero (n p)] (Δ D : ℤ) (μ : P → ℝ) (ρ : ℝ)
    {V : ℝ} (hV : V ≠ 0) (t B : ℕ) :
    UnrestrictedBoundedDuality n Δ D μ ρ V t B := by
  intro F G hF hG
  let A (source : Fin t → P) (q : FiniteOrderedTuple (UnrestrictedResidueParticle n)) : ℂ :=
    unrestrictedResidueEdgeAction n Δ D source q.2 μ ρ V B (fun _ _ _ _ => 1) G
  let R (source : Fin t → P) (q : FiniteOrderedTuple (UnrestrictedResidueParticle n)) : ℂ :=
    unrestrictedResidueEdgeAction n (-Δ) D source q.2 μ ρ V B
      (fun stores promotions _ _ => ((V ^ promotions.card / V ^ stores.card : ℝ) : ℂ)) F
  have hleft := bounded_ordered_pairing_levels μ (unrestrictedResidueWeight μ) t B F A
  have hright := bounded_ordered_pairing_levels μ (unrestrictedResidueWeight μ) t B G R
  calc
    _ = ∑ N ∈ range (B + 1), unrestrictedActionLevelPairing n μ Δ D ρ V t N B F G := hleft
    _ = ∑ N ∈ range (B + 1), unrestrictedWeightedActionLevelPairing n μ (-Δ) D ρ V t N B
        (fun stores promotions => ((V ^ promotions.card / V ^ stores.card : ℝ) : ℂ)) G F :=
      unrestricted_bounded_action_pairing_reverse n μ Δ D ρ hV t B B F G hF hG
    _ = ∑ s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B,
        (boundedOrderedStateWeight μ (unrestrictedResidueWeight μ) s : ℂ) *
          G s.1 (boundedOrderedTupleToFinite s.2) * R s.1 (boundedOrderedTupleToFinite s.2) := hright.symm
    _ = _ := by
      apply sum_congr rfl
      intro s hs
      change (boundedOrderedStateWeight μ (unrestrictedResidueWeight μ) s : ℂ) *
          G s.1 (boundedOrderedTupleToFinite s.2) * R s.1 (boundedOrderedTupleToFinite s.2) =
        (boundedOrderedStateWeight μ (unrestrictedResidueWeight μ) s : ℂ) *
          R s.1 (boundedOrderedTupleToFinite s.2) * G s.1 (boundedOrderedTupleToFinite s.2)
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem unrestricted_bounded_operator_energy_le {P : Type*} [Fintype P]
    (n : P → ℕ) [∀ p, NeZero (n p)] (Δ D : ℤ) (μ : P → ℝ)
    {ρ V v vmin vmax : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ < 1) (hv : 1 < v)
    (hvmin : 0 < vmin) (hVlo : vmin ≤ V) (hVhi : V ≤ vmax)
    (hμ : ∀ p, 0 ≤ μ p) (hmass : ∑ p, μ p ≤ 2)
    (t B T : ℕ) (ht : t ≤ T)
    (phase : UnrestrictedBoundedPhase n Δ D t B)
    (hphase : ∀ s stores promotions e fresh, ‖phase s stores promotions e fresh‖ ≤ 1)
    (f : BoundedOrderedState P (UnrestrictedResidueParticle n) t B → ℂ)
    (hf : BoundedOrderedSymmetric f) :
    (∑ s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B,
      boundedOrderedStateWeight μ (unrestrictedResidueWeight μ) s *
        ‖unrestrictedBoundedOperator n Δ D μ ρ V t B phase f s‖ ^ 2) ≤
    (unrestrictedEdgeRowBound ρ v vmin T) ^ 2 * unrestrictedEdgeReversalBound vmin vmax T *
      ∑ s : BoundedOrderedState P (UnrestrictedResidueParticle n) t B,
        boundedOrderedStateWeight μ (unrestrictedResidueWeight μ) s * ‖f s‖ ^ 2 :=
  unrestricted_bounded_operator_energy_le_of_duality n Δ D μ hρ0 hρ1 hv hvmin hVlo hVhi
    hμ hmass t B T ht (unrestricted_bounded_duality n Δ D μ ρ (hvmin.trans_le hVlo).ne' t B)
    phase hphase f hf
end
section
open Finset Filter
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateRestProduct (c L : ℝ) (r : ℕ) (hr : 0 < r)
    (x : (candidateQIndices c L) × Fin r → ℕ) : ℕ :=
  ∏ slot : {slot : (candidateQIndices c L) × Fin r // slot ≠ candidateFreeSlot c L r hr}, x slot.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_remainder_log_window {c L eps : ℝ} {r jStar J : ℕ}
    (hr : 0 < r) (hcL : 0 ≤ c * L) (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1/10)
    (hJN : J ≤ candidateQMaxIndex c L) (hJstar : J < jStar)
    (hcenter : (11/5 : ℝ) * (r : ℝ) * c = 1)
    (hepsr : eps * (r : ℝ) ≤ 1/400) (hJ : 1000 * (r : ℝ) ≤ 2^J)
    (hlarge : Real.log 16 ≤ c * L / 20)
    (x : (candidateQIndices c L) × Fin r → ℕ)
    (hx : ∀ slot, x slot ∈ candidatePrefixChoices c L eps r jStar J slot)
    {p : ℕ} (hp : p ≠ 0) (hpLog : Real.log p ≤ c * L / 100) :
    c * L ≤ Real.log (Real.exp L / ((p * candidateRestProduct c L r hr x : ℕ) : ℝ)) ∧
      Real.log (Real.exp L / ((p * candidateRestProduct c L r hr x : ℕ) : ℝ)) + Real.log 16 ≤
        (6/5 : ℝ) * c * L := by
  classical
  have hx0 : ∀ slot, x slot ≠ 0 := fun slot =>
    candidate_Q_slot_nonzero c L r jStar slot (candidatePrefixChoices_subset hcL heps1 hJstar slot (hx slot))
  have hrest0 : candidateRestProduct c L r hr x ≠ 0 := prod_ne_zero_iff.mpr (fun slot _ => hx0 slot.val)
  have hrestR : (candidateRestProduct c L r hr x : ℝ) ≠ 0 := by exact_mod_cast hrest0
  have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast hp
  have hpLog0 : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hp)
  have hsum := completed_slot_log_sum_nat_product x (candidateFreeSlot c L r hr)
    ((11/10 : ℝ) * (c * L)) (fun slot => hx0 slot.val)
  change (∑ slot, completedSlotLog x (candidateFreeSlot c L r hr) ((11/10 : ℝ) * (c * L)) slot) =
    (11/10 : ℝ) * (c * L) + Real.log (candidateRestProduct c L r hr x) at hsum
  have hmid := candidate_completed_midpoint_error hr hcL heps0 heps1 hJN hJstar hcenter hepsr hJ x hx
  have hwindow := candidate_free_log_window_of_midpoint hmid
    (rest := Real.log (candidateRestProduct c L r hr x) + Real.log p)
    (pLog := Real.log p) (by linarith) hpLog0 hpLog hlarge
  rw [Nat.cast_mul, Real.log_div (Real.exp_pos L).ne' (mul_ne_zero hpR hrestR), Real.log_exp,
    Real.log_mul hpR hrestR]
  simpa only [add_comm (Real.log p) (Real.log (candidateRestProduct c L r hr x))] using hwindow
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_remainder_log_window {c eps : ℝ} {r J : ℕ}
    (hc : 0 < c) (hr : 0 < r) (heps0 : 0 ≤ eps) (heps1 : eps ≤ 1/10)
    (hcenter : (11/5 : ℝ) * (r : ℝ) * c = 1)
    (hepsr : eps * (r : ℝ) ≤ 1/400) (hJ : 1000 * (r : ℝ) ≤ 2^J) :
    ∀ᶠ L : ℝ in atTop, ∀ jStar : ℕ, J < jStar →
      ∀ x : (candidateQIndices c L) × Fin r → ℕ,
      (∀ slot, x slot ∈ candidatePrefixChoices c L eps r jStar J slot) →
      ∀ p : ℕ, p ≠ 0 → Real.log p ≤ c * L / 100 →
      c * L ≤ Real.log (Real.exp L / ((p * candidateRestProduct c L r hr x : ℕ) : ℝ)) ∧
        Real.log (Real.exp L / ((p * candidateRestProduct c L r hr x : ℕ) : ℝ)) + Real.log 16 ≤
          (6/5 : ℝ) * c * L := by
  filter_upwards [eventually_fixed_candidateQ_prefix hc J, eventually_ge_atTop (0 : ℝ),
    eventually_ge_atTop (20 * Real.log 16 / c)] with L hprefix hL hbig
  have hJN : J ≤ candidateQMaxIndex c L := (mem_Icc.mp (hprefix (by simp))).2
  have hlarge : Real.log 16 ≤ c * L / 20 := by
    have h := (div_le_iff₀ hc).mp hbig
    nlinarith
  intro jStar hJstar x hx p hp hpLog
  exact candidate_remainder_log_window hr (mul_nonneg hc.le hL) heps0 heps1 hJN hJstar
    hcenter hepsr hJ hlarge x hx hp hpLog
end
section
open Finset
open scoped Classical
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cleanHybridStep {S G : Type*} [Fintype S] [Fintype G]
    {Ps : S → Finset ℕ} {Pb : G → Finset ℕ} {J ell : ℕ}
    (k : ℤ) (C : G → Finset (Fin J)) (source : RepeatedBigLists Pb J ell)
    (aux : PhysicalAuxLabels Pb C) (d : PhysicalSharedLists Ps J) : ℤ :=
  (k * (repeatedBigD C source aux : ℤ)) * (physicalSharedProduct d : ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cleanHybridMemoryFactor {G : Type*} [Fintype G]
    {Pb : G → Finset ℕ} {N : G → ℕ} (ρ : ℝ) (B : G → ℕ)
    (p : FixedOrderedMemoryLabels Pb N) (r : FixedOrderedResidues p) (Δ : ℤ) : ℝ := by
  classical
  exact ∏ g, if N g ≤ B g then
    ρ ^ orderedPredicateCount (fixedOrderedResidueMemory p r g) unrestrictedResidueHit *
      ρ ^ orderedPredicateCount
        (fixedOrderedResidueMemory p (fixedOrderedResidueTranslate p r Δ) g) unrestrictedResidueHit
    else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cleanHybridBetweenKernel {S G : Type*} [Fintype S] [Fintype G]
    {Ps : S → Finset ℕ} {Pb : G → Finset ℕ} {J ell : ℕ} {N : G → ℕ}
    (Vb : G → ℝ) (b : ∀ g, Pb g → ℝ) (C : G → Finset (Fin J))
    (ζ θ ρ : ℝ) (k : ℤ) (B : G → ℕ) (p : FixedOrderedMemoryLabels Pb N)
    (r : FixedOrderedResidues p)
    (K : RepeatedBigLists Pb J ell → RepeatedBigLists Pb J ell → PhysicalAuxLabels Pb C → ℂ)
    (d : PhysicalSharedLists Ps J) (aux : PhysicalAuxLabels Pb C)
    (source target : RepeatedBigLists Pb J ell) : ℂ :=
  repeatedBigKernel Vb b C ζ K aux source target *
    physicalReturnPhase θ (cleanHybridStep k C source aux d) *
    (cleanHybridMemoryFactor ρ B p r (cleanHybridStep k C source aux d) : ℂ)
end
section
open Finset Filter
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_localization_parameters {r : ℕ} (hr : 0 < r) :
    ∃ eps : ℝ, ∃ J : ℕ, 0 < eps ∧ eps ≤ 1/10 ∧
      eps * (r : ℝ) ≤ 1/400 ∧ 1000 * (r : ℝ) ≤ 2^J := by
  have hr0 : (0 : ℝ) < r := by exact_mod_cast hr
  have hr1 : (1 : ℝ) ≤ r := by exact_mod_cast hr
  obtain ⟨J, hJ⟩ := pow_unbounded_of_one_lt (1000 * (r : ℝ)) (by norm_num : (1 : ℝ) < 2)
  refine ⟨1 / (400 * (r : ℝ)), J, by positivity, ?_, ?_, hJ.le⟩
  · apply (div_le_iff₀ (by positivity : 0 < 400 * (r : ℝ))).mpr
    nlinarith
  · have heq : (1 / (400 * (r : ℝ))) * (r : ℝ) = 1/400 := by field_simp
    exact heq.le
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_hybrid_shared_product_pos {S : Type*} [Fintype S]
    {Ps : S → Finset ℕ} {J : ℕ} (d : PhysicalSharedLists Ps J)
    (hP : ∀ s p, p ∈ Ps s → 0 < p) : 0 < physicalSharedProduct d := by
  apply prod_pos
  intro s _
  exact prod_pos (fun j _ => hP s _ (d s j).property)
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cleanMemoryInputWeight {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {N : G → ℕ} (ρ : ℝ)
    (p : FixedOrderedMemoryLabels P N) (r : FixedOrderedResidues p) : ℝ :=
  ∏ g, ρ ^ orderedPredicateCount (fixedOrderedResidueMemory p r g) unrestrictedResidueHit
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cleanMemoryOutputWeight {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {N : G → ℕ} (ρ : ℝ) (B : G → ℕ)
    (p : FixedOrderedMemoryLabels P N) (r : FixedOrderedResidues p) : ℝ :=
  ∏ g, if N g ≤ B g then
    ρ ^ orderedPredicateCount (fixedOrderedResidueMemory p r g) unrestrictedResidueHit else 0
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  {P : G → Finset ℕ}
  {N : G → ℕ}
include G sharedInstance1 P N
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_hybrid_memory_factor_split  (ρ : ℝ) (B : G → ℕ)
    (p : FixedOrderedMemoryLabels P N) (r : FixedOrderedResidues p) (Δ : ℤ) :
    cleanHybridMemoryFactor ρ B p r Δ = cleanMemoryInputWeight ρ p r *
      cleanMemoryOutputWeight ρ B p (fixedOrderedResidueTranslate p r Δ) := by
  unfold cleanHybridMemoryFactor cleanMemoryInputWeight cleanMemoryOutputWeight
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro g _
  by_cases h : N g ≤ B g <;> simp only [h, if_true, if_false, mul_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_memory_input_weight_nonneg  {ρ : ℝ} (hρ : 0 ≤ ρ)
    (p : FixedOrderedMemoryLabels P N) (r : FixedOrderedResidues p) :
    0 ≤ cleanMemoryInputWeight ρ p r :=
  prod_nonneg (fun _ _ => pow_nonneg hρ _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_memory_output_weight_nonneg  {ρ : ℝ} (hρ : 0 ≤ ρ) (B : G → ℕ)
    (p : FixedOrderedMemoryLabels P N) (r : FixedOrderedResidues p) :
    0 ≤ cleanMemoryOutputWeight ρ B p r := by
  apply prod_nonneg
  intro g _
  split_ifs
  · exact pow_nonneg hρ _
  · exact le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_memory_input_weight_le_one  {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (p : FixedOrderedMemoryLabels P N) (r : FixedOrderedResidues p) :
    cleanMemoryInputWeight ρ p r ≤ 1 :=
  prod_le_one₀ (fun _ _ => pow_nonneg hρ0 _) (fun _ _ => pow_le_one₀ hρ0 hρ1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_memory_output_weight_le_one  {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (B : G → ℕ) (p : FixedOrderedMemoryLabels P N) (r : FixedOrderedResidues p) :
    cleanMemoryOutputWeight ρ B p r ≤ 1 := by
  apply prod_le_one₀
  · intro g _
    split_ifs
    · exact pow_nonneg hρ0 _
    · exact le_rfl
  · intro g _
    split_ifs
    · exact pow_le_one₀ hρ0 hρ1
    · exact zero_le_one
end
end
section
open Finset
open scoped Classical
end
section
open scoped BigOperators InnerProductSpace
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteMeasureVector {X : Type*} (μ : X → ℝ) (f : X → ℂ) :
    EuclideanSpace ℂ X := WithLp.toLp 2 (fun x => (Real.sqrt (μ x) : ℂ) * f x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_measure_vector_apply {X : Type*} (μ : X → ℝ) (f : X → ℂ) (x : X) :
    finiteMeasureVector μ f x = (Real.sqrt (μ x) : ℂ) * f x := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_measure_vector_norm_sq {X : Type*} [Fintype X]
    (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x) (f : X → ℂ) :
    ‖finiteMeasureVector μ f‖ ^ 2 = ∑ x, μ x * ‖f x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  apply Finset.sum_congr rfl
  intro x _
  rw [finite_measure_vector_apply, norm_mul, mul_pow, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hμ x)]
end
end Bounty
end
