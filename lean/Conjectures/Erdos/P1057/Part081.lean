import Conjectures.Erdos.P1057.Part080

universe u uA uE uF uG uJ uK uP uX uY v w z

section
open scoped Topology BigOperators Classical
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_prime_pattern_card_power
    {G : Type*} [Fintype G] [DecidableEq G] {J ell m : ℕ}
    (probes : G → Finset (Fin J)) (r t : Finset G) (hrt : Disjoint r t)
    (hp : ∀ g, (probes g).card ≤ m) {L a : ℝ} (hL : 2 ≤ L) (ha : 0 ≤ a)
    (hgroups : (Fintype.card G : ℝ) ≤ a * Real.log L) :
    (Fintype.card (RepeatedBigPrimePatternIndex (ell := ell) probes r t) : ℝ) ≤
      L ^ ((m : ℝ) * a * Real.log 2 + 1) := by
  have hL0 : 0 < L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hcard : Fintype.card (RepeatedBigPrimePatternIndex (ell := ell) probes r t) ≤
      1 + 2 ^ (m * Fintype.card G) := by
    simpa only [RepeatedBigPrimePatternIndex, Fintype.card_sum, Fintype.card_unit] using
      Nat.add_le_add_left (repeated_big_prime_pattern_pair_card_le_groups
        (ell := ell) probes r t hrt hp) 1
  have hcardR : (Fintype.card (RepeatedBigPrimePatternIndex (ell := ell) probes r t) : ℝ) ≤
      1 + (2 : ℝ) ^ (m * Fintype.card G) := by exact_mod_cast hcard
  have hpow := repeated_big_log_count_pow_le (L := L) (a := a) (b := 2)
    m (Fintype.card G) hL0 (by norm_num) hgroups
  have he : 0 ≤ (m : ℝ) * a * Real.log 2 := by positivity
  have hone : 1 ≤ L ^ ((m : ℝ) * a * Real.log 2) := Real.one_le_rpow hL1 he
  calc
    _ ≤ 1 + L ^ ((m : ℝ) * a * Real.log 2) := hcardR.trans (add_le_add (le_refl _) hpow)
    _ ≤ 2 * L ^ ((m : ℝ) * a * Real.log 2) := by linarith
    _ ≤ L * L ^ ((m : ℝ) * a * Real.log 2) :=
      mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hL0.le _)
    _ = _ := by rw [mul_comm, ← Real.rpow_add_one hL0.ne']
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem root_prime_high_rank_coefficient_power
    {G : Type*} [Fintype G] [DecidableEq G] {J ell m : ℕ}
    (probes : G → Finset (Fin J)) (r t : Finset G) (hrt : Disjoint r t)
    (hp : ∀ g, (probes g).card ≤ m) (small : ℕ)
    {L a A H C : ℝ} (hL : 2 ≤ L) (ha : 0 ≤ a) (hA : 1 ≤ A) (hH0 : 0 ≤ H)
    (hgroups : (Fintype.card G : ℝ) ≤ a * Real.log L)
    (hsmall : (small : ℝ) ≤ a * Real.log L) (hH : H ≤ L ^ C) :
    (A ^ small * (Fintype.card (RepeatedBigPrimePatternIndex (ell := ell) probes r t) : ℝ)) * H ≤
      L ^ (a * Real.log A + ((m : ℝ) * a * Real.log 2 + 1) + C) := by
  have hL0 : 0 < L := by linarith
  have hbase := repeated_big_group_energy_cost_le small hL0 (zero_le_one.trans hA) hsmall
  rw [max_eq_right hA] at hbase
  have hpatterns := repeated_big_prime_pattern_card_power (ell := ell) probes r t hrt hp hL ha hgroups
  calc
    _ ≤ (L ^ (a * Real.log A) * L ^ ((m : ℝ) * a * Real.log 2 + 1)) * L ^ C :=
      mul_le_mul (mul_le_mul hbase hpatterns (Nat.cast_nonneg _) (Real.rpow_nonneg hL0.le _))
        hH hH0 (mul_nonneg (Real.rpow_nonneg hL0.le _) (Real.rpow_nonneg hL0.le _))
    _ = _ := by rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_family_envelope_ge_one (s m Q : ℕ) (ξ : ℝ) :
    1 ≤ repeatedBigFamilyEnvelope s m Q ξ := by
  unfold repeatedBigFamilyEnvelope
  have h : 0 ≤ (2 : ℝ) ^ (m * s) * (((Q * Q : ℕ) : ℝ) / ξ) ^ 2 := by positivity
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_alternating_prime_kernel_norm_le_family
    {G : Type*} [Fintype G] [DecidableEq G] {J ell : ℕ}
    (P : G → Finset ℕ) (V : G → ℝ) (probes : G → Finset (Fin J))
    (r t : Finset G) (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ) (hξ : 0 < ξ)
    (time : ℕ) (i : RepeatedBigPrimePatternIndex (ell := ell) probes r t)
    (L R : PhysicalMarkLists P J ell)
    (aux : PhysicalAuxLabels P (repeatedBigPrimePatternCut probes r t i)) :
    ‖if time % 2 = 0 then
        (starRingEnd ℂ) (physicalRootPrimeKernel P V probes r t hrt Q h ξ i R L aux)
      else physicalRootPrimeKernel P V probes r t hrt Q h ξ i L R aux‖ ≤
      repeatedBigFamilyEnvelope (Fintype.card G) J Q ξ := by
  have hsum : repeatedBigPrimePatternBound probes r t Q ξ i ≤
      repeatedBigFamilyEnvelope (Fintype.card G) J Q ξ := by
    apply le_trans (single_le_sum (fun j _ =>
      repeated_big_prime_pattern_bound_nonneg probes r t Q ξ j) (mem_univ i))
    exact repeated_big_prime_pattern_bound_sum_le_envelope probes r t hrt Q ξ
  split_ifs
  · simpa only [starRingEnd_apply, norm_star] using
      (physical_root_prime_kernel_norm_le P V probes r t hrt Q h ξ hξ i R L aux).trans hsum
  · exact (physical_root_prime_kernel_norm_le P V probes r t hrt Q h ξ hξ i L R aux).trans hsum
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_pool_expectation_group_reindex
    {G H : Type*} [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
    (e : G ≃ H) (P : G → Finset ℕ) (J ell : ℕ)
    [∀ p : PhysicalPrime P, NeZero p.2.val]
    [∀ p : PhysicalPrime (fun h => P (e.symm h)), NeZero p.2.val]
    (visits : Finset ℕ) (L : ℕ → PhysicalMarkLists P J ell)
    (offset : ℕ → ℤ) (η : ℕ → ℝ) :
    poolPathResidueExpectation
        (fun v : PhysicalPrime (fun h => P (e.symm h)) => v.2.val) univ visits
        (fun v => visits.filter (fun j =>
          v ∈ physicalMarkedPrimes (physicalMarkGroupReindex e P J ell (L j))))
        (fun v j => -(offset j : ZMod v.2.val)) η =
      poolPathResidueExpectation (fun v : PhysicalPrime P => v.2.val) univ visits
        (fun v => visits.filter (fun j => v ∈ physicalMarkedPrimes (L j)))
        (fun v j => -(offset j : ZMod v.2.val)) η := by
  let : ∀ (g : G) (p : P g), NeZero p.val :=
    fun g p => inferInstanceAs (NeZero (⟨g, p⟩ : PhysicalPrime P).2.val)
  unfold poolPathResidueExpectation
  simp only [Fintype.prod_sigma, mem_physical_marked_primes]
  exact Equiv.prod_comp e.symm (fun g : G =>
    ∏ p : P g, (∑ z : ZMod p.val, activeResidueWeight visits
      (visits.filter (fun j => p.val ∈ physicalGroupMarks (L j) g))
      (fun j => -(offset j : ZMod p.val)) η z) / (p.val : ℝ))
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Reindex
variable {G H I : Type*} (e : G ≃ H) (P : G → Finset ℕ) (J ell : ℕ)
  (patterns : Finset I) (C : I → G → Finset (Fin J))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalFinitePathGroupReindex (r : ℕ) :
    (Fin (r + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell) ≃
      (Fin (r + 1) →
        PhysicalEdgeLabels (fun h => P (e.symm h)) J ell patterns (fun i h => C i (e.symm h)) ×
          PhysicalMarkLists (fun h => P (e.symm h)) J ell) :=
  Equiv.piCongrRight (fun _ => Equiv.prodCongr
    (physicalEdgeGroupReindex e P J ell patterns C) (physicalMarkGroupReindex e P J ell))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_finite_path_labels_group_reindex (r : ℕ)
    (p : Fin (r + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell) :
    finitePathLabels (physicalFinitePathGroupReindex e P J ell patterns C r p) =
      fun j => physicalEdgeGroupReindex e P J ell patterns C (finitePathLabels p j) := by
  funext j
  unfold finitePathLabels
  split <;> rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_finite_path_marks_group_reindex (r : ℕ)
    (L : PhysicalMarkLists P J ell)
    (p : Fin (r + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell) :
    finitePathMarks (physicalMarkGroupReindex e P J ell L)
      (physicalFinitePathGroupReindex e P J ell patterns C r p) =
      fun j => physicalMarkGroupReindex e P J ell (finitePathMarks L p j) := by
  funext j
  cases j with
  | zero => rfl
  | succ j =>
    simp only [finitePathMarks]
    split_ifs <;> rfl
variable [Fintype G] [Fintype H]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_bare_offset_group_reindex (k : ℕ → I → ℤ)
    (a : ℕ → PhysicalEdgeLabels P J ell patterns C)
    (L : ℕ → PhysicalMarkLists P J ell) (edges j : ℕ) :
    physicalBareOffset (fun i h => C i (e.symm h)) k
      (fun t => physicalEdgeGroupReindex e P J ell patterns C (a t))
      (fun t => physicalMarkGroupReindex e P J ell (L t)) edges j =
      physicalBareOffset C k a L edges j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [physicalBareOffset, ih, physical_bare_step_group_reindex]
variable [DecidableEq G] [DecidableEq H]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_bare_walk_scalar_group_reindex (V : G → ℝ) (ζ : ℕ → I → ℝ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
      PhysicalAuxLabels P (C i) → ℂ)
    (a : ℕ → PhysicalEdgeLabels P J ell patterns C)
    (L : ℕ → PhysicalMarkLists P J ell) (edges : ℕ) :
    physicalBareWalkScalar (fun h => V (e.symm h)) patterns (fun i h => C i (e.symm h)) ζ
      (fun t i => physicalGroupReindexedCoefficient e (C i) (K t i))
      (fun t => physicalEdgeGroupReindex e P J ell patterns C (a t))
      (fun t => physicalMarkGroupReindex e P J ell (L t)) edges =
      physicalBareWalkScalar V patterns C ζ K a L edges := by
  unfold physicalBareWalkScalar
  apply prod_congr rfl
  intro j _
  exact physical_bare_labeled_group_reindex e P J ell patterns C V (ζ _) (K _) _ _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_finite_return_scalar_group_reindex (V : G → ℝ)
    (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
      PhysicalAuxLabels P (C i) → ℂ)
    (r : ℕ) (L : PhysicalMarkLists P J ell)
    (p : Fin (r + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell) :
    physicalFiniteReturnScalar (fun h => V (e.symm h)) patterns (fun i h => C i (e.symm h)) ζ k
      (fun t i => physicalGroupReindexedCoefficient e (C i) (K t i)) r
      (physicalMarkGroupReindex e P J ell L)
      (physicalFinitePathGroupReindex e P J ell patterns C r p) =
      physicalFiniteReturnScalar V patterns C ζ k K r L p := by
  unfold physicalFiniteReturnScalar physicalBareReturnScalar
  rw [physical_finite_path_labels_group_reindex, physical_finite_path_marks_group_reindex,
    physical_bare_offset_group_reindex, physical_bare_walk_scalar_group_reindex]
end Reindex
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_finite_vertex_expectation_group_reindex
    {G H I : Type*} [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
    (e : G ≃ H) (P : G → Finset ℕ) (J ell : ℕ)
    [∀ p : PhysicalPrime P, NeZero p.2.val]
    [∀ p : PhysicalPrime (fun h => P (e.symm h)), NeZero p.2.val]
    (patterns : Finset I) (C : I → G → Finset (Fin J))
    (q : ℝ) (k : ℕ → I → ℤ) (r : ℕ) (L : PhysicalMarkLists P J ell)
    (p : Fin (r + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell) :
    physicalFiniteVertexExpectation (fun i h => C i (e.symm h)) q k r
        (physicalMarkGroupReindex e P J ell L)
        (physicalFinitePathGroupReindex e P J ell patterns C r p) =
      physicalFiniteVertexExpectation C q k r L p := by
  simp only [physicalFiniteVertexExpectation, physical_finite_path_labels_group_reindex,
    physical_finite_path_marks_group_reindex, physical_bare_offset_group_reindex]
  exact physical_pool_expectation_group_reindex e P J ell (range (r + 2))
    (finitePathMarks L p)
    (physicalBareOffset C k (finitePathLabels p) (finitePathMarks L p) (r + 1))
    (fun j => 1 - physicalEndpointSchedule q (r + 1) j)
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_residue_model_group_reindex
    {G H I : Type*} [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
    (e : G ≃ H) (P : G → Finset ℕ) (J ell : ℕ)
    [∀ p : PhysicalPrime P, NeZero p.2.val]
    [∀ p : PhysicalPrime (fun h => P (e.symm h)), NeZero p.2.val]
    (V : G → ℝ) (patterns : Finset I) (C : I → G → Finset (Fin J))
    (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
      PhysicalAuxLabels P (C i) → ℂ) (r : ℕ) :
    physicalRootResidueModel (fun h => V (e.symm h)) patterns (fun i h => C i (e.symm h))
      q ζ k (fun t i => physicalGroupReindexedCoefficient e (C i) (K t i)) r =
      physicalRootResidueModel V patterns C q ζ k K r := by
  let _ : Fintype (PhysicalEdgeLabels P J ell patterns C) := inferInstance
  let _ : Fintype (PhysicalEdgeLabels (fun h => P (e.symm h)) J ell patterns
    (fun i h => C i (e.symm h))) := inferInstance
  unfold physicalRootResidueModel
  rw [physical_state_mass_group_reindex]
  apply congrArg (fun z : ℂ => (physicalStateMass V J ell : ℂ) * z)
  rw [← Equiv.sum_comp (physicalMarkGroupReindex e P J ell)]
  apply sum_congr rfl
  intro L _
  rw [← Equiv.sum_comp (physicalFinitePathGroupReindex e P J ell patterns C r)]
  apply sum_congr rfl
  intro p _
  rw [physical_finite_return_scalar_group_reindex,
    physical_finite_vertex_expectation_group_reindex]
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Aux
variable {G : Type*} (P : G → Finset ℕ) {J : ℕ}
  (C C' : G → Finset (Fin J)) (hC : ∀ g, C' g = C g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalAuxCutEquiv : PhysicalAuxLabels P C ≃ PhysicalAuxLabels P C' where
  toFun a g j := a g ⟨j.val, by simpa only [hC g] using j.property⟩
  invFun a g j := a g ⟨j.val, by simpa only [hC g] using j.property⟩
  left_inv a := by funext g j; rfl
  right_inv a := by funext g j; rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_D_aux_cut_equiv [Fintype G] {ell : ℕ}
    (L : PhysicalMarkLists P J ell) (a : PhysicalAuxLabels P C) :
    physicalD C' L (physicalAuxCutEquiv P C C' hC a) = physicalD C L a := by
  have he : C' = C := funext hC
  subst C'
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_bare_pattern_aux_cut_equiv [Fintype G] [DecidableEq G] {ell : ℕ}
    (V : G → ℝ) (ζ ζ' : ℝ) (hζ : ζ' = ζ)
    (K : PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P C → ℂ)
    (K' : PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P C' → ℂ)
    (hK : ∀ L R a, K' L R (physicalAuxCutEquiv P C C' hC a) = K L R a)
    (a : PhysicalAuxLabels P C) (L R : PhysicalMarkLists P J ell) :
    physicalBarePatternScalar V C' ζ' K' (physicalAuxCutEquiv P C C' hC a) L R =
      physicalBarePatternScalar V C ζ K a L R := by
  have he : C' = C := funext hC
  subst C'
  subst ζ'
  have heK : K' = K := by
    funext L R a
    exact hK L R a
  rw [heK]
  rfl
end Aux
section Pattern
variable {G I I' : Type*} [Fintype I] [Fintype I']
  (f : I ≃ I') (P : G → Finset ℕ) (J ell : ℕ)
  (C : I → G → Finset (Fin J)) (C' : I' → G → Finset (Fin J))
  (hC : ∀ i g, C' (f i) g = C i g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalPatternSubtypeEquiv : ↥(univ : Finset I) ≃ ↥(univ : Finset I') where
  toFun i := ⟨f i.val, mem_univ _⟩
  invFun i := ⟨f.symm i.val, mem_univ _⟩
  left_inv i := by apply Subtype.ext; exact f.symm_apply_apply i.val
  right_inv i := by apply Subtype.ext; exact f.apply_symm_apply i.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalEdgePatternEquiv :
    PhysicalEdgeLabels P J ell univ C ≃ PhysicalEdgeLabels P J ell univ C' :=
  Equiv.prodCongr (Equiv.refl _) (Equiv.prodCongr (Equiv.refl _)
    (Equiv.sigmaCongr (physicalPatternSubtypeEquiv f)
      (fun i => physicalAuxCutEquiv P (C i.val) (C' (f i.val)) (hC i.val))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_bare_step_pattern_equiv [Fintype G]
    (k : I → ℤ) (k' : I' → ℤ) (hk : ∀ i, k' (f i) = k i)
    (a : PhysicalEdgeLabels P J ell univ C) (L : PhysicalMarkLists P J ell) :
    physicalBareStep C' k' (physicalEdgePatternEquiv f P J ell C C' hC a) L =
      physicalBareStep C k a L := by
  change k' (f a.2.2.1.val) *
    (physicalD (C' (f a.2.2.1.val)) (physicalPermuteLabels a.1 L)
      (physicalAuxCutEquiv P (C a.2.2.1.val) (C' (f a.2.2.1.val))
        (hC a.2.2.1.val) a.2.2.2) : ℕ) = _
  rw [hk, physical_D_aux_cut_equiv]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_bare_labeled_scalar_pattern_equiv [Fintype G] [DecidableEq G]
    (V : G → ℝ) (ζ : I → ℝ) (ζ' : I' → ℝ) (hζ : ∀ i, ζ' (f i) = ζ i)
    (K : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
    (K' : ∀ i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C' i) → ℂ)
    (hK : ∀ i L R a, K' (f i) L R
      (physicalAuxCutEquiv P (C i) (C' (f i)) (hC i) a) = K i L R a)
    (a : PhysicalEdgeLabels P J ell univ C) (L R : PhysicalMarkLists P J ell) :
    physicalBareLabeledScalar V univ C' ζ' K'
      (physicalEdgePatternEquiv f P J ell C C' hC a) L R =
      physicalBareLabeledScalar V univ C ζ K a L R := by
  unfold physicalBareLabeledScalar
  congr 1
  exact physical_bare_pattern_aux_cut_equiv P _ _ (hC a.2.2.1.val) V _ _
    (hζ a.2.2.1.val) _ _ (hK a.2.2.1.val) _ _ _
end Pattern
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Reindex
variable {G I I' : Type*} [Fintype I] [Fintype I']
  (f : I ≃ I') (P : G → Finset ℕ) (J ell : ℕ)
  (C : I → G → Finset (Fin J)) (C' : I' → G → Finset (Fin J))
  (hC : ∀ i g, C' (f i) g = C i g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalFinitePathPatternEquiv (r : ℕ) :
    (Fin (r + 1) → PhysicalEdgeLabels P J ell univ C × PhysicalMarkLists P J ell) ≃
      (Fin (r + 1) → PhysicalEdgeLabels P J ell univ C' × PhysicalMarkLists P J ell) :=
  Equiv.piCongrRight (fun _ => Equiv.prodCongr
    (physicalEdgePatternEquiv f P J ell C C' hC) (Equiv.refl _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_finite_path_labels_pattern_equiv (r : ℕ)
    (p : Fin (r + 1) → PhysicalEdgeLabels P J ell univ C × PhysicalMarkLists P J ell) :
    finitePathLabels (physicalFinitePathPatternEquiv f P J ell C C' hC r p) =
      fun j => physicalEdgePatternEquiv f P J ell C C' hC (finitePathLabels p j) := by
  funext j
  unfold finitePathLabels
  split <;> rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_finite_path_marks_pattern_equiv (r : ℕ)
    (L : PhysicalMarkLists P J ell)
    (p : Fin (r + 1) → PhysicalEdgeLabels P J ell univ C × PhysicalMarkLists P J ell) :
    finitePathMarks L (physicalFinitePathPatternEquiv f P J ell C C' hC r p) =
      finitePathMarks L p := by
  funext j
  cases j with
  | zero => rfl
  | succ j =>
    simp only [finitePathMarks]
    split_ifs <;> rfl
variable [Fintype G]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_bare_offset_pattern_equiv
    (k : ℕ → I → ℤ) (k' : ℕ → I' → ℤ) (hk : ∀ t i, k' t (f i) = k t i)
    (a : ℕ → PhysicalEdgeLabels P J ell univ C)
    (L : ℕ → PhysicalMarkLists P J ell) (edges j : ℕ) :
    physicalBareOffset C' k'
      (fun t => physicalEdgePatternEquiv f P J ell C C' hC (a t)) L edges j =
      physicalBareOffset C k a L edges j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [physicalBareOffset, ih,
      physical_bare_step_pattern_equiv f P J ell C C' hC _ _ (hk _)]
variable [DecidableEq G]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_bare_walk_scalar_pattern_equiv (V : G → ℝ)
    (ζ : ℕ → I → ℝ) (ζ' : ℕ → I' → ℝ) (hζ : ∀ t i, ζ' t (f i) = ζ t i)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
      PhysicalAuxLabels P (C i) → ℂ)
    (K' : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
      PhysicalAuxLabels P (C' i) → ℂ)
    (hK : ∀ t i L R a, K' t (f i) L R
      (physicalAuxCutEquiv P (C i) (C' (f i)) (hC i) a) = K t i L R a)
    (a : ℕ → PhysicalEdgeLabels P J ell univ C)
    (L : ℕ → PhysicalMarkLists P J ell) (edges : ℕ) :
    physicalBareWalkScalar V univ C' ζ' K'
      (fun t => physicalEdgePatternEquiv f P J ell C C' hC (a t)) L edges =
      physicalBareWalkScalar V univ C ζ K a L edges := by
  unfold physicalBareWalkScalar
  apply prod_congr rfl
  intro j _
  exact physical_bare_labeled_scalar_pattern_equiv f P J ell C C' hC V _ _
    (hζ _) _ _ (hK _) _ _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_finite_return_scalar_pattern_equiv (V : G → ℝ)
    (ζ : ℕ → I → ℝ) (ζ' : ℕ → I' → ℝ) (hζ : ∀ t i, ζ' t (f i) = ζ t i)
    (k : ℕ → I → ℤ) (k' : ℕ → I' → ℤ) (hk : ∀ t i, k' t (f i) = k t i)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
      PhysicalAuxLabels P (C i) → ℂ)
    (K' : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
      PhysicalAuxLabels P (C' i) → ℂ)
    (hK : ∀ t i L R a, K' t (f i) L R
      (physicalAuxCutEquiv P (C i) (C' (f i)) (hC i) a) = K t i L R a)
    (r : ℕ) (L : PhysicalMarkLists P J ell)
    (p : Fin (r + 1) → PhysicalEdgeLabels P J ell univ C × PhysicalMarkLists P J ell) :
    physicalFiniteReturnScalar V univ C' ζ' k' K' r L
      (physicalFinitePathPatternEquiv f P J ell C C' hC r p) =
      physicalFiniteReturnScalar V univ C ζ k K r L p := by
  unfold physicalFiniteReturnScalar physicalBareReturnScalar
  rw [physical_finite_path_labels_pattern_equiv, physical_finite_path_marks_pattern_equiv,
    physical_bare_offset_pattern_equiv f P J ell C C' hC k k' hk,
    physical_bare_walk_scalar_pattern_equiv f P J ell C C' hC V ζ ζ' hζ K K' hK]
variable [∀ p : PhysicalPrime P, NeZero p.2.val]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_finite_vertex_expectation_pattern_equiv (q : ℝ)
    (k : ℕ → I → ℤ) (k' : ℕ → I' → ℤ) (hk : ∀ t i, k' t (f i) = k t i)
    (r : ℕ) (L : PhysicalMarkLists P J ell)
    (p : Fin (r + 1) → PhysicalEdgeLabels P J ell univ C × PhysicalMarkLists P J ell) :
    physicalFiniteVertexExpectation C' q k' r L
      (physicalFinitePathPatternEquiv f P J ell C C' hC r p) =
      physicalFiniteVertexExpectation C q k r L p := by
  unfold physicalFiniteVertexExpectation
  simp only [physical_finite_path_labels_pattern_equiv, physical_finite_path_marks_pattern_equiv,
    physical_bare_offset_pattern_equiv f P J ell C C' hC k k' hk]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_residue_model_pattern_equiv (V : G → ℝ) (q : ℝ)
    (ζ : ℕ → I → ℝ) (ζ' : ℕ → I' → ℝ) (hζ : ∀ t i, ζ' t (f i) = ζ t i)
    (k : ℕ → I → ℤ) (k' : ℕ → I' → ℤ) (hk : ∀ t i, k' t (f i) = k t i)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
      PhysicalAuxLabels P (C i) → ℂ)
    (K' : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
      PhysicalAuxLabels P (C' i) → ℂ)
    (hK : ∀ t i L R a, K' t (f i) L R
      (physicalAuxCutEquiv P (C i) (C' (f i)) (hC i) a) = K t i L R a)
    (r : ℕ) :
    physicalRootResidueModel V univ C' q ζ' k' K' r =
      physicalRootResidueModel V univ C q ζ k K r := by
  let _ : Fintype (PhysicalEdgeLabels P J ell univ C) := inferInstance
  let _ : Fintype (PhysicalEdgeLabels P J ell univ C') := inferInstance
  unfold physicalRootResidueModel
  apply congrArg (fun z : ℂ => (physicalStateMass V J ell : ℂ) * z)
  apply sum_congr rfl
  intro L _
  rw [← Equiv.sum_comp (physicalFinitePathPatternEquiv f P J ell C C' hC r)]
  apply sum_congr rfl
  intro p _
  rw [physical_finite_return_scalar_pattern_equiv f P J ell C C' hC V ζ ζ' hζ k k' hk K K' hK,
    physical_finite_vertex_expectation_pattern_equiv f P J ell C C' hC q k k' hk]
end Reindex
end Bounty
end
section
open scoped Classical
namespace Bounty
section Reindex
variable {G H : Type*} [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
  {J ell : ℕ} (e : G ≃ H) (P : G → Finset ℕ)
  (probes : G → Finset (Fin J)) (r t : Finset H)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootPrimeGroupAux
    (i : RepeatedBigPrimePatternIndex (ell := ell) probes
      (r.map e.symm.toEmbedding) (t.map e.symm.toEmbedding))
    (a : PhysicalAuxLabels (fun g => P (e.symm g))
      (fun g => repeatedBigPrimePatternCut probes
        (r.map e.symm.toEmbedding) (t.map e.symm.toEmbedding) i (e.symm g))) :
    PhysicalAuxLabels (fun g => P (e.symm g))
      (repeatedBigPrimePatternCut (fun g => probes (e.symm g)) r t
        ((repeatedBigPrimePatternEquiv e.symm.toEmbedding probes r t).symm i)) :=
  fun g j => a g ⟨j.val, by
    exact (congrArg (fun s : Finset (Fin J) => j.val ∈ s)
      (repeated_big_prime_pattern_equiv_symm_cut e.symm.toEmbedding probes r t i g)).mp
        j.property⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_reindexed_root_prime_kernel
    (V : G → ℝ) (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ)
    (i : RepeatedBigPrimePatternIndex (ell := ell) probes
      (r.map e.symm.toEmbedding) (t.map e.symm.toEmbedding))
    (L R : PhysicalMarkLists (fun g => P (e.symm g)) J ell)
    (a : PhysicalAuxLabels (fun g => P (e.symm g))
      (fun g => repeatedBigPrimePatternCut probes
        (r.map e.symm.toEmbedding) (t.map e.symm.toEmbedding) i (e.symm g))) :
    physicalGroupReindexedCoefficient e
      (repeatedBigPrimePatternCut probes
        (r.map e.symm.toEmbedding) (t.map e.symm.toEmbedding) i)
      (physicalRootPrimeKernel P V probes
        (r.map e.symm.toEmbedding) (t.map e.symm.toEmbedding)
        ((Finset.disjoint_map e.symm.toEmbedding).mpr hrt) Q h ξ i) L R a =
    physicalRootPrimeKernel (fun g => P (e.symm g)) (fun g => V (e.symm g))
      (fun g => probes (e.symm g)) r t hrt Q h ξ
      ((repeatedBigPrimePatternEquiv e.symm.toEmbedding probes r t).symm i) L R
      (physicalRootPrimeGroupAux e P probes r t i a) := by
  let C := repeatedBigPrimePatternCut probes
    (r.map e.symm.toEmbedding) (t.map e.symm.toEmbedding) i
  have hL : (fun g => ((physicalMarkGroupReindex e P J ell).symm L) (e.symm g)) = L :=
    (physicalMarkGroupReindex e P J ell).apply_symm_apply L
  have hR : (fun g => ((physicalMarkGroupReindex e P J ell).symm R) (e.symm g)) = R :=
    (physicalMarkGroupReindex e P J ell).apply_symm_apply R
  have ha : (fun g => ((physicalAuxGroupReindex e P J C).symm a) (e.symm g)) = a :=
    (physicalAuxGroupReindex e P J C).apply_symm_apply a
  have hk := physical_root_prime_kernel_equiv e.symm.toEmbedding P V probes r t hrt Q h ξ i
    ((physicalMarkGroupReindex e P J ell).symm L)
    ((physicalMarkGroupReindex e P J ell).symm R)
    ((physicalAuxGroupReindex e P J C).symm a)
  unfold physicalGroupReindexedCoefficient
  refine hk.trans ?_
  simp only [Equiv.toEmbedding_apply]
  rw [hL, hR]
  apply congrArg (physicalRootPrimeKernel (fun g => P (e.symm g))
    (fun g => V (e.symm g)) (fun g => probes (e.symm g)) r t hrt Q h ξ
    ((repeatedBigPrimePatternEquiv e.symm.toEmbedding probes r t).symm i) L R)
  funext g j
  exact congrFun (congrFun ha g) ⟨j.val, by
    exact (congrArg (fun s : Finset (Fin J) => j.val ∈ s)
      (repeated_big_prime_pattern_equiv_symm_cut e.symm.toEmbedding probes r t i g)).mp
        j.property⟩
end Reindex
end Bounty
end
section
open scoped Classical
namespace Bounty
section Maps
variable {G H : Type*} [DecidableEq G] [DecidableEq H] {J ell : ℕ}
  (e : G ≃ H) (probes : G → Finset (Fin J))
  (rG tG : Finset G) (rH tH : Finset H)
  (hr : rH.map e.symm.toEmbedding = rG) (ht : tH.map e.symm.toEmbedding = tG)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootPrimePatternEquivOfMaps :
    RepeatedBigPrimePatternIndex (ell := ell) probes rG tG ≃
      RepeatedBigPrimePatternIndex (ell := ell) (fun g => probes (e.symm g)) rH tH := by
  subst rG
  subst tG
  exact (repeatedBigPrimePatternEquiv e.symm.toEmbedding probes rH tH).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_prime_pattern_equiv_of_maps_cut
    (i : RepeatedBigPrimePatternIndex (ell := ell) probes rG tG) (g : H) :
    repeatedBigPrimePatternCut (fun g => probes (e.symm g)) rH tH
      (physicalRootPrimePatternEquivOfMaps e probes rG tG rH tH hr ht i) g =
      repeatedBigPrimePatternCut probes rG tG i (e.symm g) := by
  subst rG
  subst tG
  exact repeated_big_prime_pattern_equiv_symm_cut e.symm.toEmbedding probes rH tH i g
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootPrimeAuxOfMaps (P : G → Finset ℕ)
    (i : RepeatedBigPrimePatternIndex (ell := ell) probes rG tG)
    (a : PhysicalAuxLabels (fun g => P (e.symm g))
      (fun g => repeatedBigPrimePatternCut probes rG tG i (e.symm g))) :
    PhysicalAuxLabels (fun g => P (e.symm g))
      (repeatedBigPrimePatternCut (fun g => probes (e.symm g)) rH tH
        (physicalRootPrimePatternEquivOfMaps e probes rG tG rH tH hr ht i)) :=
  fun g j => a g ⟨j.val, by
    exact (congrArg (fun s : Finset (Fin J) => j.val ∈ s)
      (physical_root_prime_pattern_equiv_of_maps_cut e probes rG tG rH tH hr ht i g)).mp
        j.property⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_reindexed_root_prime_kernel_of_maps
    [Fintype G] [Fintype H] (P : G → Finset ℕ) (V : G → ℝ)
    (hrtG : Disjoint rG tG) (hrtH : Disjoint rH tH) (Q : ℕ) (h ξ : ℝ)
    (i : RepeatedBigPrimePatternIndex (ell := ell) probes rG tG)
    (L R : PhysicalMarkLists (fun g => P (e.symm g)) J ell)
    (a : PhysicalAuxLabels (fun g => P (e.symm g))
      (fun g => repeatedBigPrimePatternCut probes rG tG i (e.symm g))) :
    physicalGroupReindexedCoefficient e (repeatedBigPrimePatternCut probes rG tG i)
      (physicalRootPrimeKernel P V probes rG tG hrtG Q h ξ i) L R a =
    physicalRootPrimeKernel (fun g => P (e.symm g)) (fun g => V (e.symm g))
      (fun g => probes (e.symm g)) rH tH hrtH Q h ξ
      (physicalRootPrimePatternEquivOfMaps e probes rG tG rH tH hr ht i) L R
      (physicalRootPrimeAuxOfMaps e probes rG tG rH tH hr ht P i a) := by
  subst rG
  subst tG
  exact physical_group_reindexed_root_prime_kernel e P probes rH tH V hrtH Q h ξ i L R a
end Maps
section Original
variable {G H : Type*} [DecidableEq G] [DecidableEq H] {J ell : ℕ}
  (e : G ≃ H) (probes : G → Finset (Fin J)) (r t : Finset G)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootPrimeGroupPattern :
    RepeatedBigPrimePatternIndex (ell := ell) probes r t ≃
      RepeatedBigPrimePatternIndex (ell := ell) (fun g => probes (e.symm g))
        (r.map e.toEmbedding) (t.map e.toEmbedding) :=
  physicalRootPrimePatternEquivOfMaps e probes r t (r.map e.toEmbedding) (t.map e.toEmbedding)
    (by simp [Finset.map_map]) (by simp [Finset.map_map])
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootPrimeGroupOriginalAux (P : G → Finset ℕ)
    (i : RepeatedBigPrimePatternIndex (ell := ell) probes r t)
    (a : PhysicalAuxLabels (fun g => P (e.symm g))
      (fun g => repeatedBigPrimePatternCut probes r t i (e.symm g))) :
    PhysicalAuxLabels (fun g => P (e.symm g))
      (repeatedBigPrimePatternCut (fun g => probes (e.symm g))
        (r.map e.toEmbedding) (t.map e.toEmbedding) (physicalRootPrimeGroupPattern e probes r t i)) :=
  physicalRootPrimeAuxOfMaps e probes r t (r.map e.toEmbedding) (t.map e.toEmbedding)
    (by simp [Finset.map_map]) (by simp [Finset.map_map]) P i a
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_prime_group_pattern_cut
    (i : RepeatedBigPrimePatternIndex (ell := ell) probes r t) (g : H) :
    repeatedBigPrimePatternCut (fun g => probes (e.symm g))
      (r.map e.toEmbedding) (t.map e.toEmbedding) (physicalRootPrimeGroupPattern e probes r t i) g =
      repeatedBigPrimePatternCut probes r t i (e.symm g) :=
  physical_root_prime_pattern_equiv_of_maps_cut e probes r t
    (r.map e.toEmbedding) (t.map e.toEmbedding)
    (by simp [Finset.map_map]) (by simp [Finset.map_map]) i g
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_reindexed_root_prime_kernel_original
    [Fintype G] [Fintype H] (P : G → Finset ℕ) (V : G → ℝ)
    (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ)
    (i : RepeatedBigPrimePatternIndex (ell := ell) probes r t)
    (L R : PhysicalMarkLists (fun g => P (e.symm g)) J ell)
    (a : PhysicalAuxLabels (fun g => P (e.symm g))
      (fun g => repeatedBigPrimePatternCut probes r t i (e.symm g))) :
    physicalGroupReindexedCoefficient e (repeatedBigPrimePatternCut probes r t i)
      (physicalRootPrimeKernel P V probes r t hrt Q h ξ i) L R a =
    physicalRootPrimeKernel (fun g => P (e.symm g)) (fun g => V (e.symm g))
      (fun g => probes (e.symm g)) (r.map e.toEmbedding) (t.map e.toEmbedding)
      ((Finset.disjoint_map e.toEmbedding).mpr hrt) Q h ξ
      (physicalRootPrimeGroupPattern e probes r t i) L R
      (physicalRootPrimeGroupOriginalAux e probes r t P i a) :=
  physical_group_reindexed_root_prime_kernel_of_maps e probes r t
    (r.map e.toEmbedding) (t.map e.toEmbedding)
    (by simp [Finset.map_map]) (by simp [Finset.map_map]) P V hrt
    ((Finset.disjoint_map e.toEmbedding).mpr hrt) Q h ξ i L R a
end Original
end Bounty
end
section
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_reindexed_alternating_root_prime_kernel
    {G H : Type*} [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
    {J ell : ℕ} (e : G ≃ H) (P : G → Finset ℕ)
    (probes : G → Finset (Fin J)) (r t : Finset G)
    (V : G → ℝ) (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ) (time : ℕ)
    (i : RepeatedBigPrimePatternIndex (ell := ell) probes r t)
    (L R : PhysicalMarkLists (fun g => P (e.symm g)) J ell)
    (a : PhysicalAuxLabels (fun g => P (e.symm g))
      (fun g => repeatedBigPrimePatternCut probes r t i (e.symm g))) :
    physicalGroupReindexedCoefficient e
      (repeatedBigPrimePatternCut probes r t i)
      (fun x y aux => if time % 2 = 0 then
        (starRingEnd ℂ) (physicalRootPrimeKernel P V probes r t hrt Q h ξ i y x aux)
        else physicalRootPrimeKernel P V probes r t hrt Q h ξ i x y aux) L R a =
    if time % 2 = 0 then
      (starRingEnd ℂ) (physicalRootPrimeKernel
        (fun g => P (e.symm g)) (fun g => V (e.symm g))
        (fun g => probes (e.symm g)) (r.map e.toEmbedding) (t.map e.toEmbedding)
        ((Finset.disjoint_map e.toEmbedding).mpr hrt) Q h ξ
        (physicalRootPrimeGroupPattern e probes r t i) R L
        (physicalRootPrimeGroupOriginalAux e probes r t P i a))
    else physicalRootPrimeKernel
      (fun g => P (e.symm g)) (fun g => V (e.symm g))
      (fun g => probes (e.symm g)) (r.map e.toEmbedding) (t.map e.toEmbedding)
      ((Finset.disjoint_map e.toEmbedding).mpr hrt) Q h ξ
      (physicalRootPrimeGroupPattern e probes r t i) L R
      (physicalRootPrimeGroupOriginalAux e probes r t P i a) := by
  by_cases ht : time % 2 = 0
  · simp only [ht, if_true]
    exact congrArg (starRingEnd ℂ)
      (physical_group_reindexed_root_prime_kernel_original e probes r t P V hrt Q h ξ i R L a)
  · simp only [ht, if_false]
    exact physical_group_reindexed_root_prime_kernel_original e probes r t P V hrt Q h ξ i L R a
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_prime_residue_model_group_reindex
    {G H : Type*} [Fintype G] [Fintype H] [DecidableEq G] [DecidableEq H]
    (e : G ≃ H) (P : G → Finset ℕ) (J ell : ℕ)
    [∀ p : PhysicalPrime P, NeZero p.2.val]
    [∀ p : PhysicalPrime (fun g => P (e.symm g)), NeZero p.2.val]
    (V : G → ℝ) (probes : G → Finset (Fin J)) (r t : Finset G)
    (hrt : Disjoint r t) (Q : ℕ) (h ξ q : ℝ)
    (ζ : ℕ → ℝ) (k : ℕ → ℤ) (n : ℕ) :
    physicalRootResidueModel V
        (univ : Finset (RepeatedBigPrimePatternIndex (ell := ell) probes r t))
        (repeatedBigPrimePatternCut probes r t) q
        (fun time _ => ζ time) (fun time _ => k time)
        (fun time i x y aux => if time % 2 = 0 then
          (starRingEnd ℂ) (physicalRootPrimeKernel P V probes r t hrt Q h ξ i y x aux)
          else physicalRootPrimeKernel P V probes r t hrt Q h ξ i x y aux) n =
      physicalRootResidueModel (fun g => V (e.symm g))
        (univ : Finset (RepeatedBigPrimePatternIndex (ell := ell)
          (fun g => probes (e.symm g)) (r.map e.toEmbedding) (t.map e.toEmbedding)))
        (repeatedBigPrimePatternCut (fun g => probes (e.symm g))
          (r.map e.toEmbedding) (t.map e.toEmbedding)) q
        (fun time _ => ζ time) (fun time _ => k time)
        (fun time i x y aux => if time % 2 = 0 then
          (starRingEnd ℂ) (physicalRootPrimeKernel
            (fun g => P (e.symm g)) (fun g => V (e.symm g))
            (fun g => probes (e.symm g)) (r.map e.toEmbedding) (t.map e.toEmbedding)
            ((Finset.disjoint_map e.toEmbedding).mpr hrt) Q h ξ i y x aux)
          else physicalRootPrimeKernel
            (fun g => P (e.symm g)) (fun g => V (e.symm g))
            (fun g => probes (e.symm g)) (r.map e.toEmbedding) (t.map e.toEmbedding)
            ((Finset.disjoint_map e.toEmbedding).mpr hrt) Q h ξ i x y aux) n := by
  let C0 := repeatedBigPrimePatternCut (ell := ell) probes r t
  let C1 := repeatedBigPrimePatternCut (ell := ell) (fun g => probes (e.symm g))
    (r.map e.toEmbedding) (t.map e.toEmbedding)
  let K0 := fun (time : ℕ) (i : RepeatedBigPrimePatternIndex (ell := ell) probes r t)
      (x y : PhysicalMarkLists P J ell) (aux : PhysicalAuxLabels P (C0 i)) =>
    if time % 2 = 0 then
      (starRingEnd ℂ) (physicalRootPrimeKernel P V probes r t hrt Q h ξ i y x aux)
      else physicalRootPrimeKernel P V probes r t hrt Q h ξ i x y aux
  let K1 := fun (time : ℕ) (i : RepeatedBigPrimePatternIndex (ell := ell)
      (fun g => probes (e.symm g)) (r.map e.toEmbedding) (t.map e.toEmbedding))
      (x y : PhysicalMarkLists (fun g => P (e.symm g)) J ell)
      (aux : PhysicalAuxLabels (fun g => P (e.symm g)) (C1 i)) =>
    if time % 2 = 0 then
      (starRingEnd ℂ) (physicalRootPrimeKernel
        (fun g => P (e.symm g)) (fun g => V (e.symm g))
        (fun g => probes (e.symm g)) (r.map e.toEmbedding) (t.map e.toEmbedding)
        ((Finset.disjoint_map e.toEmbedding).mpr hrt) Q h ξ i y x aux)
      else physicalRootPrimeKernel
        (fun g => P (e.symm g)) (fun g => V (e.symm g))
        (fun g => probes (e.symm g)) (r.map e.toEmbedding) (t.map e.toEmbedding)
        ((Finset.disjoint_map e.toEmbedding).mpr hrt) Q h ξ i x y aux
  change physicalRootResidueModel V univ C0 q (fun time _ => ζ time)
    (fun time _ => k time) K0 n =
      physicalRootResidueModel (fun g => V (e.symm g)) univ C1 q
        (fun time _ => ζ time) (fun time _ => k time) K1 n
  rw [← physical_root_residue_model_group_reindex e P J ell V univ C0 q
    (fun time _ => ζ time) (fun time _ => k time) K0 n]
  symm
  apply physical_root_residue_model_pattern_equiv
    (physicalRootPrimeGroupPattern e probes r t) (fun g => P (e.symm g)) J ell
    (fun i g => C0 i (e.symm g)) C1
    (physical_root_prime_group_pattern_cut e probes r t)
    (fun g => V (e.symm g)) q
    (fun time _ => ζ time) (fun time _ => ζ time) (fun _ _ => rfl)
    (fun time _ => k time) (fun time _ => k time) (fun _ _ => rfl)
    (fun time i => physicalGroupReindexedCoefficient e (C0 i) (K0 time i)) K1
  intro time i x y aux
  have haux :
      physicalAuxCutEquiv (fun g => P (e.symm g))
        (fun g => C0 i (e.symm g))
        (C1 ((physicalRootPrimeGroupPattern e probes r t) i))
        (physical_root_prime_group_pattern_cut e probes r t i) aux =
      physicalRootPrimeGroupOriginalAux e probes r t P i aux := by
    funext g j
    rfl
  rw [haux]
  exact (physical_group_reindexed_alternating_root_prime_kernel
    e P probes r t V hrt Q h ξ time i x y aux).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_prime_residue_model_finset_reindex
    (S : Finset ℕ) (P : S → Finset ℕ) (J ell : ℕ)
    [inst : ∀ p : PhysicalPrime P, NeZero p.2.val]
    (V : S → ℝ) (probes : S → Finset (Fin J)) (r t : Finset S)
    (hrt : Disjoint r t) (Q : ℕ) (h ξ q : ℝ)
    (ζ : ℕ → ℝ) (k : ℕ → ℤ) (n : ℕ) :
    let e : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
    letI : ∀ p : PhysicalPrime (fun g => P (e.symm g)), NeZero p.2.val :=
      fun p => inst ⟨e.symm p.1, p.2⟩
    physicalRootResidueModel V
        (univ : Finset (RepeatedBigPrimePatternIndex (ell := ell) probes r t))
        (repeatedBigPrimePatternCut probes r t) q
        (fun time _ => ζ time) (fun time _ => k time)
        (fun time i x y aux => if time % 2 = 0 then
          (starRingEnd ℂ) (physicalRootPrimeKernel P V probes r t hrt Q h ξ i y x aux)
          else physicalRootPrimeKernel P V probes r t hrt Q h ξ i x y aux) n =
      physicalRootResidueModel (fun g => V (e.symm g))
        (univ : Finset (RepeatedBigPrimePatternIndex (ell := ell)
          (fun g => probes (e.symm g)) (r.map e.toEmbedding) (t.map e.toEmbedding)))
        (repeatedBigPrimePatternCut (fun g => probes (e.symm g))
          (r.map e.toEmbedding) (t.map e.toEmbedding)) q
        (fun time _ => ζ time) (fun time _ => k time)
        (fun time i x y aux => if time % 2 = 0 then
          (starRingEnd ℂ) (physicalRootPrimeKernel
            (fun g => P (e.symm g)) (fun g => V (e.symm g))
            (fun g => probes (e.symm g)) (r.map e.toEmbedding) (t.map e.toEmbedding)
            ((Finset.disjoint_map e.toEmbedding).mpr hrt) Q h ξ i y x aux)
          else physicalRootPrimeKernel
            (fun g => P (e.symm g)) (fun g => V (e.symm g))
            (fun g => probes (e.symm g)) (r.map e.toEmbedding) (t.map e.toEmbedding)
            ((Finset.disjoint_map e.toEmbedding).mpr hrt) Q h ξ i x y aux) n := by
  let e : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let : ∀ p : PhysicalPrime (fun g => P (e.symm g)), NeZero p.2.val :=
    fun p => inst ⟨e.symm p.1, p.2⟩
  exact physical_root_prime_residue_model_group_reindex e P J ell V probes r t hrt Q h ξ q ζ k n
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Weights
variable {G : Type*} {P : G → Finset ℕ}
  (V : G → ℝ) (q : ℝ) (edges : ℕ)
  (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hV : ∀ g, 0 < V g)
  (hMass : ∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g)
  (hsize : ∀ g (p : P g), 2 * (edges + 1) ≤ p.val)
include hq0 hq1 hV hsize
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_endpoint_weight_pos (g : G) (p : P g) :
    0 < ((p.val : ℝ) * physicalEndpointBaseline q edges p.val)⁻¹ / V g := by
  exact physical_endpoint_beta_pos V q edges hq0 hq1 g (hV g) p
    (by have := hsize g p; omega) (hsize g p)
include hMass
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_endpoint_weight_sum_bounds (g : G) :
    1 ≤ ∑ p : P g, ((p.val : ℝ) * physicalEndpointBaseline q edges p.val)⁻¹ / V g ∧
      (∑ p : P g, ((p.val : ℝ) * physicalEndpointBaseline q edges p.val)⁻¹ / V g) ≤ 2 := by
  exact physical_endpoint_beta_mass_bounds V q edges hq0 hq1 g (hV g) (hMass g)
    (fun p => by have := hsize g p; omega) (hsize g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_endpoint_weight_sum_le_two (g : G) :
    (∑ p : P g, ((p.val : ℝ) * physicalEndpointBaseline q edges p.val)⁻¹ / V g) ≤ 2 :=
  (physical_root_endpoint_weight_sum_bounds V q edges hq0 hq1 hV hMass hsize g).2
end Weights
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Pullback
variable {G H : Type*} [Fintype G] [Fintype H] [DecidableEq G]
  (groups : Finset G) (e : {g // g ∉ groupsᶜ} ≃ H)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_reindexed_big_univ_map :
    (univ : Finset H).map (physicalReindexedBigEmbedding (fun g => g ∈ groupsᶜ) e) =
      groups := by
  ext g
  constructor
  · intro hg
    obtain ⟨h, _, hh⟩ := mem_map.mp hg
    have hm : (e.symm h).val ∈ groups := by
      simpa only [mem_compl, not_not] using (e.symm h).property
    change (e.symm h).val = g at hh
    exact hh ▸ hm
  · intro hg
    let g' : {g // g ∉ groupsᶜ} := ⟨g, by simpa only [mem_compl, not_not] using hg⟩
    refine mem_map.mpr ⟨e g', mem_univ _, ?_⟩
    change (e.symm (e g')).val = g
    rw [e.symm_apply_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_reindexed_big_subsets_pullback
    (rN tN : Finset G) (hrN : rN ⊆ groups) (htN : tN ⊆ groups)
    (hrt : Disjoint rN tN) :
    ∃ r t : Finset H,
      r.map (physicalReindexedBigEmbedding (fun g => g ∈ groupsᶜ) e) = rN ∧
      t.map (physicalReindexedBigEmbedding (fun g => g ∈ groupsᶜ) e) = tN ∧
      r.card = rN.card ∧ t.card = tN.card ∧ Disjoint r t := by
  let f := physicalReindexedBigEmbedding (fun g => g ∈ groupsᶜ) e
  have hu : (univ : Finset H).map f = groups := physical_reindexed_big_univ_map groups e
  have hr' : rN ⊆ (univ : Finset H).map f := by simpa only [hu] using hrN
  have ht' : tN ⊆ (univ : Finset H).map f := by simpa only [hu] using htN
  obtain ⟨r, _, hr⟩ := subset_map_iff.mp hr'
  obtain ⟨t, _, ht⟩ := subset_map_iff.mp ht'
  refine ⟨r, t, hr.symm, ht.symm, ?_, ?_, ?_⟩
  · rw [hr, card_map]
  · rw [ht, card_map]
  · apply (disjoint_map f).mp
    simpa only [← hr, ← ht] using hrt
end Pullback
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_endpoint_half_low_rank_ghost_budgets {vmax : ℝ} (hvmax : 0 ≤ vmax)
    (edges : ℕ) :
    1 < 100*(vmax+1) ∧ ∀ j : ℕ,
      physicalEndpointSchedule (1/2) edges j/(9/10 : ℝ)^2 +
        ((1-physicalEndpointSchedule (1/2) edges j)/(9/10 : ℝ))/(100*(vmax+1)) ≤ 1 ∧
      ∀ V : ℝ, 0 ≤ V → V ≤ vmax →
        physicalEndpointSchedule (1/2) edges j/(9/10 : ℝ)^2 +
          (((1-physicalEndpointSchedule (1/2) edges j)*V)/(9/10 : ℝ))/(100*(vmax+1)) ≤ 1 := by
  obtain ⟨hu, h⟩ := physical_endpoint_half_ghost_budgets hvmax edges
  refine ⟨hu, fun j => ⟨(h j).1, ?_⟩⟩
  intro V hV0 hV
  have hhalf0 : 0 ≤ V/2 := by positivity
  have hhalf : V/2 ≤ vmax := by linarith
  have htwo : 2*(V/2) = V := by ring
  simpa only [htwo] using (h j).2 (V/2) hhalf0 hhalf
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_root_prime_avoidance {scale K : ℝ}
    (hscale : 0 < scale) (hK : 0 ≤ K) :
    ∀ᶠ L : ℝ in atTop, ∀ i ∈ candidatePIndices scale L,
      ∀ p ∈ candidatePBand (scale * L) i,
      ∀ k ∈ Icc (-(typeIIAdmissibleDeterminantBound L K : ℤ))
        (typeIIAdmissibleDeterminantBound L K : ℤ),
      k ≠ 0 → ¬ (p : ℤ) ∣ k := by
  obtain ⟨v, V, _, _, hpools⟩ := exists_candidate_P_pool_bounds hscale
  filter_upwards [hpools, eventually_ge_atTop (3 : ℝ),
    eventually_mul_rpow_log_add_le_rpow (a := 0) (b := 1/10) (c := 1)
      (by norm_num) (by norm_num) zero_lt_one (K+88) (Real.log 3)] with L hpools hL hlog
  intro i hi p hp k hk hk0 hdiv
  have hL0 : 0 < L := by linarith
  have hprime := ((hpools.2.2.2.2.2 i hi).2.2 p hp).2.1
  have hexp : 3 * L ^ (K+88) ≤ Real.exp (L ^ (1/10 : ℝ)) := by
    calc
      _ = Real.exp ((K+88)*Real.log L+Real.log 3) := by
        rw [Real.exp_add, mul_comm (K+88) (Real.log L), ← Real.rpow_def_of_pos hL0, Real.exp_log (by norm_num : (0 : ℝ) < 3)]
        ring
      _ ≤ _ := Real.exp_le_exp.mpr (by
        simpa only [Real.rpow_zero, mul_one, one_mul] using hlog)
  have hdet := determinant_bound_le_three_rpow_public (by linarith : 1 ≤ L) hK
  have hkdet : |(k : ℝ)| ≤ (typeIIAdmissibleDeterminantBound L K : ℝ) := by
    apply abs_le.mpr
    constructor
    · exact_mod_cast (mem_Icc.mp hk).1
    · exact_mod_cast (mem_Icc.mp hk).2
  have hkprime : |(k : ℝ)| < (p : ℝ) := hkdet.trans_lt ((hdet.trans hexp).trans_lt hprime)
  have hkprimeZ : |k| < (p : ℤ) := by exact_mod_cast hkprime
  have hpdvd : (p : ℤ) ∣ |k| := (dvd_abs (p : ℤ) k).mpr hdiv
  exact (not_le_of_gt hkprimeZ) (Int.le_of_dvd (abs_pos.mpr hk0) hpdvd)
end Bounty
end
section
open Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_root_birth_rarity_gap (C : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ m : ℕ, (m : ℝ) ≤ L ^ 6 →
      ∀ β : ℝ, 0 ≤ β → β ≤ C * Real.exp (-(L ^ (3/10 : ℝ))) →
        (m : ℝ) ^ 2 * β ≤ Real.exp (-(L ^ (1/4 : ℝ))) := by
  let D := max C 1
  have hD : 0 < D := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_mul_rpow_log_add_le_rpow (a := 0) (b := 1/4) (c := 1)
      (by norm_num) (by norm_num) zero_lt_one 12 (Real.log D),
    eventually_mul_rpow_add_le_mul_rpow (a := 1/4) (b := 3/10) (c := 1)
      (by norm_num) (by norm_num) zero_lt_one 2 0] with L hL hlog hpower
  simp only [Real.rpow_zero, mul_one, one_mul] at hlog
  simp only [add_zero, one_mul] at hpower
  have hexp : D * L ^ 12 * Real.exp (-(L ^ (3/10 : ℝ))) ≤
      Real.exp (-(L ^ (1/4 : ℝ))) := by
    have he : Real.exp (Real.log D + 12 * Real.log L - L ^ (3/10 : ℝ)) =
        D * L ^ 12 * Real.exp (-(L ^ (3/10 : ℝ))) := by
      rw [sub_eq_add_neg, Real.exp_add, Real.exp_add, Real.exp_log hD]
      congr 2
      rw [show (12 : ℝ) = (12 : ℕ) by norm_num, Real.exp_nat_mul, Real.exp_log hL]
    rw [← he]
    exact Real.exp_le_exp.mpr (by linarith)
  intro m hm β hβ hβC
  have hm2 : (m : ℝ) ^ 2 ≤ L ^ 12 := by
    have hp := pow_le_pow_left₀ (Nat.cast_nonneg m) hm 2
    simpa only [← pow_mul] using hp
  have hβD : β ≤ D * Real.exp (-(L ^ (3/10 : ℝ))) :=
    hβC.trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (Real.exp_pos _).le)
  calc
    _ ≤ L ^ 12 * β := mul_le_mul_of_nonneg_right hm2 hβ
    _ ≤ L ^ 12 * (D * Real.exp (-(L ^ (3/10 : ℝ)))) :=
      mul_le_mul_of_nonneg_left hβD (pow_nonneg hL.le _)
    _ = D * L ^ 12 * Real.exp (-(L ^ (3/10 : ℝ))) := by ring
    _ ≤ _ := hexp
end Bounty
end
section
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_birth_card_polynomial
    (M T B N : ℕ) {L : ℝ} (hL : 4 ≤ L)
    (hM : (M : ℝ) ≤ L) (hT : (T : ℝ) ≤ L)
    (hB : (B : ℝ) ≤ L ^ 2) (hN : (N : ℝ) ≤ L) :
    (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => T) B
      ((List.range (4 * N + 1)).map (physicalSelectedFineTag N))) : ℝ) ≤ L ^ 6 := by
  have hL0 : 0 ≤ L := by linarith
  have hL1 : 1 ≤ L := by linarith
  have hLL : L ≤ L ^ 2 := by nlinarith
  have hmax : max (B : ℝ) (T : ℝ) ≤ L ^ 2 := max_le hB (hT.trans hLL)
  have hc := full_mixed_common_birth_card_le (fun _ : Fin M => T) B T
    (fun _ => le_rfl) ((List.range (4 * N + 1)).map (physicalSelectedFineTag N))
  simp only [List.length_map, List.length_range] at hc
  have hc' : (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => T) B
      ((List.range (4 * N + 1)).map (physicalSelectedFineTag N))) : ℝ) ≤
      (M : ℝ) * T + (4 * (N : ℝ) + 1) * ((M : ℝ) * max (B : ℝ) (T : ℝ)) := by
    exact_mod_cast hc
  have hprod : (M : ℝ) * T ≤ L * L :=
    mul_le_mul hM hT (Nat.cast_nonneg _) hL0
  have hfac : (M : ℝ) * max (B : ℝ) (T : ℝ) ≤ L * L ^ 2 :=
    mul_le_mul hM hmax (le_max_of_le_left (Nat.cast_nonneg _)) hL0
  have hlen : 4 * (N : ℝ) + 1 ≤ 5 * L := by linarith
  have hterm : (4 * (N : ℝ) + 1) * ((M : ℝ) * max (B : ℝ) (T : ℝ)) ≤
      (5 * L) * (L * L ^ 2) :=
    mul_le_mul hlen hfac (mul_nonneg (Nat.cast_nonneg _)
      (le_max_of_le_left (Nat.cast_nonneg _))) (by positivity)
  have h24 : L ^ 2 ≤ L ^ 4 := by
    calc
      L ^ 2 = 1 * L ^ 2 := by ring
      _ ≤ L ^ 2 * L ^ 2 := mul_le_mul_of_nonneg_right (by nlinarith) (sq_nonneg L)
      _ = L ^ 4 := by ring
  have h46 : 6 * L ^ 4 ≤ L ^ 6 := by
    calc
      _ ≤ L ^ 2 * L ^ 4 := mul_le_mul_of_nonneg_right (by nlinarith) (pow_nonneg hL0 4)
      _ = _ := by ring
  exact hc'.trans ((add_le_add hprod hterm).trans (by nlinarith))
end Bounty
end
section
open Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_physical_selected_birth_card_polynomial (T : ℕ) (C : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ M N B : ℕ,
      (M : ℝ) ≤ C * Real.log L →
      (N : ℝ) ≤ 2 * (Nat.ceil (L ^ (13/25 : ℝ)) : ℝ) + 1 →
      (B : ℝ) ≤ L ^ 2 →
      (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => T) B
        ((List.range (4 * N + 1)).map (physicalSelectedFineTag N))) : ℝ) ≤ L ^ 6 := by
  filter_upwards [eventually_ge_atTop (4 : ℝ), eventually_ge_atTop (T : ℝ),
    eventually_log_times_rpow_lt (a := 0) (b := 1) zero_lt_one C,
    eventually_repeated_big_visit_density_le (alpha := 13/25) (tau := 1)
      zero_lt_one (by norm_num)] with L hL hT hgroups hedges
  intro M N B hM hN hB
  have hM' : C * Real.log L < L := by
    simpa only [Real.rpow_zero, Real.rpow_one, mul_one] using hgroups
  have hN' : (N : ℝ) ≤ L := by
    simpa only [Real.rpow_one] using hedges N hN
  exact physical_selected_birth_card_polynomial M T B N hL (hM.trans hM'.le) hT hB hN'
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_root_birth_card_linear_cap (J ell : ℕ) (C : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ M : ℕ, (M : ℝ) ≤ C * Real.log L →
      (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) (Nat.ceil L)
        ((List.range (4 * (2 * Nat.ceil (L ^ (13/25 : ℝ))) + 1)).map
          (physicalSelectedFineTag (2 * Nat.ceil (L ^ (13/25 : ℝ)))))) : ℝ) ≤ L ^ 6 := by
  filter_upwards [eventually_physical_selected_birth_card_polynomial (J + ell) C,
    eventually_ge_atTop (4 : ℝ)] with L hcount hL
  intro M hM
  apply hcount M (2 * Nat.ceil (L ^ (13/25 : ℝ))) (Nat.ceil L) hM
  · push_cast
    linarith
  · have hceil := Nat.ceil_lt_add_one (by linarith : 0 ≤ L)
    nlinarith
end Bounty
end
section
open Filter
namespace Bounty
end Bounty
end
end
section
open scoped Topology BigOperators Classical
section
open Filter Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure CandidateNumberedPoolBounds (scale L vmin vmax : ℝ) {N M : ℕ}
    (P : Fin N → Finset ℕ) (groups : Finset (Fin N))
    (reindex : {g // g ∉ groupsᶜ} ≃ Fin M) : Prop where
  one_le : 1 ≤ L
  small_card : groupsᶜ.card = (candidateSmallPIndices scale L).card
  big_card : M = (candidateBigPIndices scale L).card
  disjoint : Pairwise (fun i j => Disjoint (P i) (P j))
  mass_lower : ∀ i, vmin ≤ ∑ p ∈ P i, 1 / (p : ℝ)
  mass_upper : ∀ i, (∑ p ∈ P i, 1 / (p : ℝ)) ≤ vmax
  prime : ∀ i p, p ∈ P i → p.Prime
  big_card_le : (M : ℝ) ≤ (2 / (5 * Real.log 2)) * Real.log L
  big_band : ∀ g : Fin M, ∃ a b : ℝ, P (reindex.symm g).val = primeBand a b ∧
    Real.exp (L ^ (1/4 : ℝ)) ≤ a ∧ 0 ≤ b
  big_log : ∀ (g : Fin M) p, p ∈ P (reindex.symm g).val →
    Real.log (p : ℝ) ≤ L ^ (1/2 : ℝ)
  big_lower : ∀ (g : Fin M) p, p ∈ P (reindex.symm g).val →
    Real.exp (L ^ (1/4 : ℝ)) ≤ (p : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_numbered_pool_bounds {scale : ℝ} (hscale : 0 < scale) :
    ∃ vmin vmax : ℝ, 0 < vmin ∧ 0 < vmax ∧ ∀ᶠ L : ℝ in atTop,
      ∀ {N M : ℕ} (E : Fin N ≃ ↥(candidatePIndices scale L))
        (e : {g // g ∉ (candidateRootBigGroups scale L E)ᶜ} ≃ Fin M),
      CandidateNumberedPoolBounds scale L vmin vmax
        (candidateRootPools scale L E) (candidateRootBigGroups scale L E) e := by
  obtain ⟨vmin,vmax,hvmin,hvmax,hpool⟩ := exists_candidate_P_pool_bounds hscale
  refine ⟨vmin,vmax,hvmin,hvmax,?_⟩
  filter_upwards [hpool, eventually_candidate_big_band_endpoints hscale,
    eventually_candidate_small_big_indices_disjoint hscale] with L hp hb hd
  intro N M E e
  let P := candidateRootPools scale L E
  let groups := candidateRootBigGroups scale L E
  have hM : M = (candidateBigPIndices scale L).card := by
    have hc := Fintype.card_congr e
    have hce : Fintype.card {g // g ∉ groupsᶜ} = groups.card := by
      simp only [mem_compl, not_not, Fintype.card_coe]
    rw [Fintype.card_fin] at hc
    exact hc.symm.trans (hce.trans (candidate_root_big_groups_card scale L E))
  have hbig (g : Fin M) : (E (e.symm g).val).val ∈ candidateBigPIndices scale L := by
    apply (candidate_root_big_groups_mem scale L E _).mp
    simpa only [mem_compl, not_not] using (e.symm g).property
  have hlo : Real.exp (L ^ (1/4 : ℝ)) ≤ Real.exp (L ^ (3/10 : ℝ)) :=
    Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hp.1 (by norm_num))
  have hhi : Real.exp (L ^ (2/5 : ℝ)) ≤ Real.exp (L ^ (1/2 : ℝ)) :=
    Real.exp_le_exp.mpr (Real.rpow_le_rpow_of_exponent_le hp.1 (by norm_num))
  refine ⟨hp.1, candidate_root_small_groups_card scale L E hd, hM, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact hp.2.2.2.2.1 (fun h => hij (E.injective (Subtype.ext h)))
  · intro i
    exact (hp.2.2.2.2.2 (E i).val (E i).property).1
  · intro i
    exact (hp.2.2.2.2.2 (E i).val (E i).property).2.1
  · intro i p hpi
    exact ((hp.2.2.2.2.2 (E i).val (E i).property).2.2 p hpi).1
  · rw [hM]
    have hc : ((candidateBigPIndices scale L).card : ℝ) ≤
        ((candidatePIndices scale L).card : ℝ) := by
      exact_mod_cast card_le_card (show candidateBigPIndices scale L ⊆
        candidatePIndices scale L from subset_union_right)
    exact hc.trans hp.2.2.2.1
  · intro g
    obtain ⟨a,b,heq,ha,_,hb0⟩ := hb _ (hbig g)
    exact ⟨a,b,heq,hlo.trans ha,hb0⟩
  · intro g p hpg
    obtain ⟨a,b,heq,ha,hbhi,hb0⟩ := hb _ (hbig g)
    change p ∈ candidatePBand (scale * L) (E (e.symm g).val).val at hpg
    rw [heq] at hpg
    obtain ⟨hprime,_,hpb⟩ := (mem_primeBand_iff ((Real.exp_pos _).le.trans ha) hb0 p).mp hpg
    calc
      Real.log (p : ℝ) ≤ Real.log (Real.exp (L ^ (1/2 : ℝ))) :=
        Real.log_le_log (by exact_mod_cast hprime.pos) (hpb.trans (hbhi.trans hhi))
      _ = _ := Real.log_exp _
  · intro g p hpg
    obtain ⟨a,b,heq,ha,_,hb0⟩ := hb _ (hbig g)
    change p ∈ candidatePBand (scale * L) (E (e.symm g).val).val at hpg
    rw [heq] at hpg
    exact (hlo.trans ha).trans
      ((mem_primeBand_iff ((Real.exp_pos _).le.trans ha) hb0 p).mp hpg).2.1.le
end Bounty
end
section
open Finset Filter
open scoped Topology BigOperators Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def CandidateNumberedProjectedEdgeCosts
    (scale L vmin vmax A Cbad E z C₂ tau q w x : ℝ) (m J : ℕ) : Prop :=
    let Q := ⌊L ^ q⌋₊
    let h := L ^ (-w)
    let ξ := L ^ (-x)
    ∀ {N M n B : ℕ} (index : Fin N ≃ ↥(candidatePIndices scale L)),
    let P := candidateRootPools scale L index
    let groups := candidateRootBigGroups scale L index
    ∀ (reindex : {g // g ∉ groupsᶜ} ≃ Fin M),
    ∀ [∀ z : PhysicalPrime P, NeZero z.2.val]
      [∀ z : PhysicalPrime (fun a : ↥groupsᶜ => P a.val), NeZero z.2.val]
      [∀ g (p : P (reindex.symm g).val), NeZero p.val],
    ∀ (hPs : ∀ (a : ↥groupsᶜ) p, p ∈ P a.val → Nat.Prime p)
      (hPb : ∀ (g : Fin M) p, p ∈ P (reindex.symm g).val → Nat.Prime p)
      (hcross : ∀ (a : ↥groupsᶜ) (g : Fin M), Disjoint (P a.val) (P (reindex.symm g).val)),
    let V := fun i => ∑ p ∈ P i, 1 / (p : ℝ)
    ∀ probes : Fin N → Finset (Fin J), (∀ g : Fin M, (probes (reindex.symm g).val).card = m) →
    ∀ r t : Finset (Fin M), ∀ hrt : Disjoint r t,
    (1 / (80 * Real.log 2)) * Real.log L ≤ (r.card : ℝ) → (1 / (80 * Real.log 2)) * Real.log L ≤ (t.card : ℝ) →
    ∀ (ζ : ℕ → ℝ) (k : ℕ → ℤ) (θ : ℝ),
    (∀ j : Fin (n + 1), |ζ (n-j.val)| ≤ L ^ z) →
    (∀ j : Fin (n + 1), k (n-j.val) ≠ 0) →
    (∀ j : Fin (n + 1), ((k (n-j.val)).natAbs : ℝ) ≤ L ^ C₂) →
    ∀ baseline : (g : Fin M) → P (reindex.symm g).val → ℝ,
    ∀ T : ℝ, 0 ≤ T → T ≤ L ^ tau →
    (∀ (g : Fin M) (p : P (reindex.symm g).val), baseline g p = 1 - T / (p.val : ℝ)) →
    (∀ g p, 1 / 2 ≤ baseline g p ∧ baseline g p ≤ 1) →
    ∀ (retention : Fin (n + 2) → ℝ)
      (code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := 1) (n := n) (B := B))
      (encode : ((g : Fin M) × P (reindex.symm g).val) → ℤ)
      (ν : (Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + 1) B
          ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))) ×
        Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + 1) B
          ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))))) → ℝ),
    let f := physicalReindexedBigEmbedding (fun g => g ∈ groupsᶜ) reindex
    let patterns := (univ : Finset (RepeatedBigPrimePatternIndex (ell := 1)
      probes (r.map f) (t.map f)))
    let C := repeatedBigPrimePatternCut (ell := 1) probes (r.map f) (t.map f)
    let ζroot := fun time (_ : RepeatedBigPrimePatternIndex (ell := 1)
      probes (r.map f) (t.map f)) => ζ time
    let kroot := fun time (_ : RepeatedBigPrimePatternIndex (ell := 1)
      probes (r.map f) (t.map f)) => k time
    let β := fun (g : Fin M) (p : P (reindex.symm g).val) =>
      ((p.val : ℝ)*baseline g p)⁻¹
    let hC : ∀ i : patterns, ∀ a : ↥groupsᶜ, C i.val a.val = ∅ :=
      fun i a => physical_root_prime_full_pattern_small_cut groups reindex probes r t i.val a
    let K := fun (time : ℕ)
      (i : RepeatedBigPrimePatternIndex (ell := 1) probes (r.map f) (t.map f))
      (L R : PhysicalMarkLists P J 1) (aux : PhysicalAuxLabels P (C i)) =>
      if time % 2 = 0 then
        (starRingEnd ℂ) (physicalRootPrimeKernel P V probes (r.map f) (t.map f)
          ((Finset.disjoint_map f).mpr hrt) Q h ξ i R L aux)
      else physicalRootPrimeKernel P V probes (r.map f) (t.map f)
        ((Finset.disjoint_map f).mpr hrt) Q h ξ i L R aux
    let row := physicalRootFourierRow groups reindex patterns C hC kroot V (1/2) ζroot K θ β retention (9/10)
      hPs hPb hcross code encode ν
    let Wroot := physicalSmallBigMeasure (fun a : ↥groupsᶜ => V a.val)
      (productMemoryWeight (fun g p => β g p / V (reindex.symm g).val)
        (fun g => unrestrictedResidueWeight (fun p => β g p / V (reindex.symm g).val)))
    let decay := A ^ groupsᶜ.card *
      (L ^ (-E) + 2 * repeatedBigFamilyEnvelope M m Q ξ *
        Real.sqrt ((B : ℝ) / (((J + 1).choose 1) ^ groupsᶜ.card : ℕ)) *
        Real.sqrt (unrestrictedEdgeEnergyBound (9/10) (100*(vmax+1)) vmin vmax (1 + m) ^ M))
    let excess := max decay (repeatedBigFamilyEnvelope M m Q ξ * Cbad ^ groupsᶜ.card *
      Real.sqrt (unrestrictedEdgeEnergyBound (9/10) (100*(vmax+1)) vmin vmax (1 + m) ^ M))
    0 < decay ∧ decay ≤ excess ∧
      ∀ (j : Fin (n + 1))
        (F : PhysicalRootMixedState (P := P) (J := J) (ell := 1) (B := B) groups reindex → ℂ),
      (∀ d, ProductMemorySymmetric (fun x => F (d,x))) →
      cleanActiveNorm Wroot (row none (row (some (.inr j)) (row none F))) ≤
        (if j ∈ physicalSelectedAffectedEdges (fun _ : Fin M => J + 1) B (n + 1) code
          then excess else decay) * cleanActiveNorm Wroot F
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_numbered_projected_edge_costs {scale : ℝ} (hscale : 0 < scale) :
    ∃ vmin vmax : ℝ, 0 < vmin ∧ 0 < vmax ∧
      (∀ᶠ L : ℝ in atTop, ∀ {N M : ℕ} (index : Fin N ≃ ↥(candidatePIndices scale L))
        (reindex : {g // g ∉ (candidateRootBigGroups scale L index)ᶜ} ≃ Fin M),
        CandidateNumberedPoolBounds scale L vmin vmax
          (candidateRootPools scale L index) (candidateRootBigGroups scale L index) reindex) ∧
      ∀ C₂ : ℝ, ∃ A Cbad : ℝ, 1 ≤ A ∧ 1 ≤ Cbad ∧
      ∀ (E D z tau : ℝ) (m J : ℕ), 0 ≤ D → 0 ≤ z → 0 ≤ tau → 1 ≤ m →
      (1 / (80 * Real.log 2)) * Real.log (((1 : ℕ) : ℝ)^1 / (m : ℝ)^1) / 2 ≤ -(E+2) →
      (m : ℝ)*(2 / (5 * Real.log 2))*Real.log 3+E+2 ≤ D →
      let κ := (2 / (5 * Real.log 2)) * Real.log (primeFiberFactorBound vmin m)
      let s₁ : ℝ := 1/2+1/2
      let A₀ := D+2*(s₁+1)
      let q := 2*κ+(s₁+1)+2*A₀+3
      let w := 4*q+max z q+A₀+2
      let x := (s₁+w+2)+2*A₀+2
      ∀ᶠ L : ℝ in atTop,
        CandidateNumberedProjectedEdgeCosts scale L vmin vmax A Cbad E z C₂ tau q w x m J := by
  obtain ⟨vmin,vmax,hvmin,hvmax,hpool⟩ := exists_candidate_numbered_pool_bounds hscale
  refine ⟨vmin,vmax,hvmin,hvmax,hpool,?_⟩
  intro C₂
  obtain ⟨A,Cbad,hA,hCbad,hcost⟩ := WeakZeroFree.actual_exists_realized_root_projected_edge_costs
    (qsmall := (1/2 : ℝ)) (by norm_num) (by norm_num) hvmin hscale 1 C₂
  refine ⟨A,Cbad,hA,hCbad,?_⟩
  intro E D z tau m J hD hz htau hm hgap hDgap κ s₁ A₀ q w x
  have ha : (0 : ℝ) ≤ 2 / (5 * Real.log 2) := by positivity
  have hactual := hcost (1/4) (1/2) z (2/(5*Real.log 2)) vmin D (1/2) E
    (1/(80*Real.log 2)) tau m J (by norm_num) (by norm_num) hz ha hvmin hD
    (by norm_num) htau (by norm_num) hm hgap hDgap
  filter_upwards [hactual,hpool,
    eventually_mul_rpow_le_exp_rpow q 2 (c := (1/4 : ℝ)) (by norm_num)] with L hc hp hq
  let Q := ⌊L ^ q⌋₊
  intro N M n B index P groups reindex _ _ _ hPs hPb hcross V
    probes hprobes r t hrt hr ht ζ k θ hζ hk hkmax baseline T hT hTmax hbaseline hbaselineBounds
  have hd := hp index reindex
  have hLpos : 0 < L := lt_of_lt_of_le zero_lt_one hd.one_le
  have hinj : Function.Injective (fun g : Fin M => (reindex.symm g).val) := by
    intro g h heq
    exact reindex.symm.injective (Subtype.ext heq)
  have hbdis : Pairwise (fun g h : Fin M => Disjoint (P (reindex.symm g).val)
      (P (reindex.symm h).val)) := hd.disjoint.comp_of_injective hinj
  have hprime : ∀ (g : Fin M) p, p ∈ P (reindex.symm g).val → p.Prime ∧ Q < p := by
    intro g p hp
    refine ⟨hd.prime _ p hp, ?_⟩
    have hpow : 0 < L^q := Real.rpow_pos_of_pos hLpos _
    have hfloor : (Q : ℝ) ≤ L^q := Nat.floor_le hpow.le
    have hlow := hd.big_lower g p hp
    have hlt : (Q : ℝ) < (p : ℝ) := by linarith
    exact_mod_cast hlt
  exact hc P groups reindex hPs hPb hcross
    (candidateRootMixedPoolRealization scale L index reindex) V hbdis hprime
    (fun _ => rfl) (fun g => hd.mass_lower _) hd.big_log hd.big_card_le hd.big_band
    probes hprobes r t hrt hr ht ζ k θ hζ hk hkmax baseline T (Real.exp (L^(1/4 : ℝ)))
    hT hTmax le_rfl (fun g p => hd.big_lower g p.val p.property) hbaseline hbaselineBounds
    (fun a => hd.mass_lower a.val) (9/10) (100*(vmax+1)) vmax (by norm_num) (by norm_num)
    (by linarith) (fun g => hd.mass_upper _)
end Bounty
end
section
open Filter Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_numbered_edge_parameter_order {scale : ℝ} (hscale : 0 < scale) :
    ∃ vmin vmax : ℝ, 0 < vmin ∧ 0 < vmax ∧
      (∀ᶠ L : ℝ in atTop, ∀ {N M : ℕ} (index : Fin N ≃ ↥(candidatePIndices scale L))
        (reindex : {g // g ∉ (candidateRootBigGroups scale L index)ᶜ} ≃ Fin M),
        CandidateNumberedPoolBounds scale L vmin vmax
          (candidateRootPools scale L index) (candidateRootBigGroups scale L index) reindex) ∧
      ∀ C₂ : ℝ, ∃ A Cbad : ℝ, 1 ≤ A ∧ 1 ≤ Cbad ∧
      let Kghost := physicalGhostUniformEnergyBound (9/10) vmax (100*(vmax+1))
      ∀ Etarget z tau : ℝ, 0 ≤ Etarget → 0 ≤ z → 0 ≤ tau →
    let a : ℝ := 2 / (5 * Real.log 2)
    let Cv := max 0 (candidateMixedRareCostExponent 1 Kghost)
    let G := Etarget + 1 + Cv + 2
    0 ≤ G ∧ Etarget + 1 + Cv + 2 ≤ G ∧
    ∃ (E : ℝ) (m : ℕ) (D : ℝ),
      E = G + candidateMixedRareCostExponent A 1 + 1 ∧
      1 ≤ m ∧ 0 ≤ D ∧
      (1 / (80 * Real.log 2)) * Real.log (((1 : ℕ) : ℝ)^1 / (m : ℝ)^1) / 2 ≤ -(E+2) ∧
      (m : ℝ)*a*Real.log 3 + E+2 ≤ D ∧
      let κ := a * Real.log (primeFiberFactorBound vmin m)
      let s₁ := (1/2 : ℝ) + 1/2
      let A₀ := D + 2*(s₁+1)
      let q := 2*κ + (s₁+1) + 2*A₀ + 3
      let w := 4*q + max z q + A₀ + 2
      let x := (s₁+w+2) + 2*A₀ + 2
      let C := (m : ℝ)*a*Real.log 2 + 4*q + 2*x + 1
      let Kedge := unrestrictedEdgeEnergyBound (9/10) (100*(vmax+1)) vmin vmax (1+m)
      let Ca := max 0 (C + candidateMixedRareCostExponent Cbad Kedge)
      0 ≤ q ∧ 0 ≤ w ∧ 0 ≤ x ∧ 0 ≤ C ∧ 0 ≤ Ca ∧ 0 ≤ Cv ∧
      ∀ J₀ : ℕ, ∃ J : ℕ, max m J₀ ≤ J ∧
        let Ch := max 0 (candidateMixedRareCostExponent 1 ((2 : ℝ)^(2*(J+1))))
        0 ≤ Ch ∧ ∀ᶠ L : ℝ in atTop,
          CandidateNumberedProjectedEdgeCosts scale L vmin vmax A Cbad E z C₂ tau q w x m J ∧
          let Q := ⌊L^q⌋₊
          let ξ := L^(-x)
          let small := (candidateSmallPIndices scale L).card
          let big := (candidateBigPIndices scale L).card
          let F := repeatedBigFamilyEnvelope big m Q ξ
          0 ≤ F ∧ F ≤ L^C ∧ ∀ cap : ℕ, cap ≤ Nat.ceil (L^2) →
            let decay := A^small * (L^(-E) +
              2*F*Real.sqrt ((cap : ℝ)/(((J+1).choose 1)^small : ℕ))*Real.sqrt (Kedge^big))
            decay ≤ L^(-G) ∧ max decay (F*Cbad^small*Real.sqrt (Kedge^big)) ≤ L^Ca ∧
              Real.sqrt (Kghost^big) ≤ L^Cv ∧ (2 : ℝ)^((J+1)*big) ≤ L^Ch := by
  obtain ⟨vmin,vmax,hvmin,hvmax,hpool,hcost⟩ :=
    exists_candidate_numbered_projected_edge_costs hscale
  refine ⟨vmin,vmax,hvmin,hvmax,hpool,?_⟩
  intro C₂
  obtain ⟨A,Cbad,hA,hCbad,hcost⟩ := hcost C₂
  refine ⟨A,Cbad,hA,hCbad,?_⟩
  intro Kghost Etarget z tau hEt hz ht a Cv G
  have hKghost : 0 ≤ Kghost := (Real.exp_pos _).le
  have hs := exists_candidate_selected_parameter_order hscale candidate_selection_beta_pos
    1 (by norm_num) A Cbad (Etarget+1) (1/2) z (1/2) (9/10) (100*(vmax+1))
    vmin vmax Kghost (by linarith) (by linarith) (by linarith) (by norm_num) hz
    (by norm_num) hKghost
  obtain ⟨hG,hgain,E,m,D,hE,hm,hD,hgap,hDgap,hs⟩ := hs
  refine ⟨hG,hgain,E,m,D,hE,hm,hD,hgap,hDgap,?_⟩
  intro κ s₁ A₀ q w x C Kedge Ca
  obtain ⟨hq,hw,hx,hC,hCa,hCv,hs⟩ := hs
  refine ⟨hq,hw,hx,hC,hCa,hCv,?_⟩
  intro J₀
  obtain ⟨J,hJ,hCh,hbudget⟩ := hs J₀
  refine ⟨J,hJ,hCh,?_⟩
  exact (hcost E D z tau m J hD hz ht hm hgap hDgap).and hbudget
end Bounty
end
end
section
open scoped Topology BigOperators Classical
section
open scoped BigOperators Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem actual_root_half_parameters
    {G : Type*} (P : G → Finset ℕ) (V : G → ℝ) (edges : ℕ)
    (L vmin vmax : ℝ) (hvmin : 0 < vmin) (hvmax : 0 ≤ vmax)
    (hVmin : ∀ g, vmin ≤ V g) (hVmax : ∀ g, V g ≤ vmax)
    (hMass : ∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g)
    (hsize : ∀ g (p : P g), 2 * (edges + 1) ≤ p.val)
    (hprime : ∀ g (p : P g), Real.exp (L ^ (3/10 : ℝ)) ≤ (p.val : ℝ)) :
    let v := 100 * (vmax + 1)
    let η := (2 / vmin) * Real.exp (-(L ^ (3/10 : ℝ)))
    let ε := max (2 / vmin) (2 * vmax * v / ((9/10 : ℝ) * vmin)) *
      Real.exp (-(L ^ (3/10 : ℝ)))
    1 < v ∧ 0 < η ∧ η ≤ ε ∧ 0 < ε ∧
      (∀ g (p : P g),
        0 < ((p.val : ℝ) * physicalEndpointBaseline (1/2) edges p.val)⁻¹ / V g ∧
        ((p.val : ℝ) * physicalEndpointBaseline (1/2) edges p.val)⁻¹ / V g ≤ η) ∧
      (∀ g, (∑ p : P g,
        ((p.val : ℝ) * physicalEndpointBaseline (1/2) edges p.val)⁻¹ / V g) ≤ 2) ∧
      (∀ j : ℕ,
        0 ≤ physicalEndpointSchedule (1/2) edges j ∧
        physicalEndpointSchedule (1/2) edges j ≤ 1 ∧
        physicalEndpointSchedule (1/2) edges j / (9/10 : ℝ)^2 +
          ((1 - physicalEndpointSchedule (1/2) edges j) / (9/10 : ℝ)) / v ≤ 1 ∧
        ∀ g,
          physicalEndpointSchedule (1/2) edges j / (9/10 : ℝ)^2 +
            (((1 - physicalEndpointSchedule (1/2) edges j) * V g) / (9/10 : ℝ)) / v ≤ 1 ∧
          physicalEndpointSchedule (1/2) edges j / (9/10 : ℝ)^2 +
            (((1 - physicalEndpointSchedule (1/2) edges j) * (2 * V g)) / (9/10 : ℝ)) / v ≤ 1) ∧
      (∀ (j : ℕ) g,
        |(1 - physicalEndpointSchedule (1/2) edges j) * V g / (9/10 : ℝ)| * η * v ≤ ε) := by
  intro v η ε
  have hq0 : (0 : ℝ) ≤ 1/2 := by norm_num
  have hq1 : (1/2 : ℝ) ≤ 1 := by norm_num
  have hVpos : ∀ g, 0 < V g := fun g => hvmin.trans_le (hVmin g)
  have hv : 1 < v := by dsimp only [v]; linarith
  have hr := root_birth_rarity_envelope_bounds (L := L) (vmax := vmax)
    (ρ := (9/10 : ℝ)) (v := v) hvmin (by norm_num) (by linarith)
  have hs (j : ℕ) := physical_endpoint_schedule_unit hq0 hq1 edges j
  have hghost := physical_endpoint_half_ghost_budgets hvmax edges
  refine ⟨hv, hr.1, hr.2.1, hr.2.2.1, ?_, ?_, ?_, ?_⟩
  · intro g p
    refine ⟨physical_root_endpoint_weight_pos V (1/2) edges hq0 hq1 hVpos hsize g p, ?_⟩
    have hp0 : 0 < p.val := by have := hsize g p; omega
    exact physical_root_reciprocal_atom_bound p.val hvmin (hVmin g)
      (physical_endpoint_baseline_bounds hq0 hq1 edges p.val hp0 (hsize g p)).1
      (hprime g p)
  · exact physical_root_endpoint_weight_sum_le_two V (1/2) edges hq0 hq1 hVpos hMass hsize
  · intro j
    refine ⟨(hs j).1, (hs j).2, (hghost.2 j).1, ?_⟩
    intro g
    refine ⟨?_, (hghost.2 j).2 (V g) (hVpos g).le (hVmax g)⟩
    exact root_ghost_scalar_budget (hs j).1
      (physical_endpoint_half_schedule_le_three_quarters edges j) hvmax
      (hVpos g).le ((hVmax g).trans (by linarith))
  · intro j g
    exact hr.2.2.2 _ (V g) (hs j).1 (hs j).2 (hVmin g) (hVmax g)
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_physical_root_half_high_rank_power {vs vmin vmax : ℝ}
    (hvs : 0 < vs) (hvmin : 0 < vmin) (hvmax : 0 ≤ vmax) (ell : ℕ) :
    ∃ Ahi : ℝ, 1 ≤ Ahi ∧
    ∀ (I : Type) (N M J n B : ℕ) (P : Fin N → Finset ℕ)
      (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
      [∀ z : PhysicalPrime P, NeZero z.2.val]
      (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
      (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
      (k : ℕ → I → ℤ) (V : Fin N → ℝ) (_i0 : patterns)
      (ζ : ℕ → I → ℝ)
      (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
        PhysicalAuxLabels P (C i) → ℂ)
      (encode : ((g : Fin M) × P (e.symm g).val) → ℤ), Function.Injective encode →
      ∀ (L Cgroup Ccoeff Arow Hkernel : ℝ) (T : ℕ),
      1 ≤ L → 0 ≤ Cgroup → 0 ≤ Ccoeff → 1 ≤ Arow → 1 ≤ Hkernel →
      Real.exp (2 * vmax * (100 * (vmax + 1)) / (9/10 : ℝ)) ≤ Arow →
      unrestrictedEdgeRowBound (9/10) (100 * (vmax + 1)) vmin T ≤ Arow →
      (∀ s : ↥groupsᶜ, vs ≤ V s.val) →
      (∀ g : Fin M, vmin ≤ V (e.symm g).val) →
      (∀ g : Fin M, V (e.symm g).val ≤ vmax) →
      (∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g) →
      (∀ g p, p ∈ P g → Nat.Prime p) →
      Pairwise (fun g h => Disjoint (P g) (P h)) →
      (∀ (g : Fin M) (p : P (e.symm g).val), 2 * (n + 2) ≤ p.val) →
      (∀ (g : Fin M) (p : P (e.symm g).val),
        Real.exp (L ^ (3/10 : ℝ)) ≤ (p.val : ℝ)) →
      (∀ (i : patterns) (g : Fin M),
        (physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val))ᶜ.card ≤ T) →
      (M : ℝ) ≤ Cgroup * Real.log L →
      (Ahi ^ groupsᶜ.card * (patterns.card : ℝ)) * Hkernel ≤ L ^ Ccoeff →
      (∀ time < n + 1, ∀ i ∈ patterns, ∀ U W aux, ‖K time i U W aux‖ ≤ Hkernel) →
      let budget := Ccoeff + 4 * Cgroup * Real.log Arow +
        (Cgroup * ((J + ell : ℕ) : ℝ)) * Real.log 2
      let ε := max (2 / vmin)
        (2 * vmax * (100 * (vmax + 1)) / ((9/10 : ℝ) * vmin)) *
          Real.exp (-(L ^ (3/10 : ℝ)))
      0 ≤ budget ∧ 0 < ε ∧ ∀ θ : ℝ,
      ∀ code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B),
      ‖physicalRootForestContribution groups e patterns C hC k V (1/2) ζ K θ
        (fun (g : Fin M) (p : P (e.symm g).val) =>
          ((p.val : ℝ) * physicalEndpointBaseline (1/2) (n + 1) p.val)⁻¹)
        (fun j => physicalEndpointSchedule (1/2) (n + 1) j.val) (9/10) code‖ ≤
        L ^ (budget * (((n + 1 : ℕ) : ℝ) + 1)) * ε ^ birthForestRank code := by
  obtain ⟨Ahi, hAhi, hbound⟩ := exists_physical_root_high_rank_contribution_power_le
    (qmax := (3/4 : ℝ)) (vs := vs) (by norm_num) (by norm_num) hvs ell
  refine ⟨Ahi, hAhi, ?_⟩
  intro I N M J n B P groups e _ patterns C hC k V i0 ζ K encode hinj
    L Cgroup Ccoeff Arow Hkernel T hL hCgroup hCcoeff hArow hHkernel hrowghost hrowedge
    hVs hVmin hVmax hMass hP hdis hsize hprime hT hM hcoeff hK budget ε
  let v := 100 * (vmax + 1)
  let η := (2 / vmin) * Real.exp (-(L ^ (3/10 : ℝ)))
  let β := fun (g : Fin M) (p : P (e.symm g).val) =>
    ((p.val : ℝ) * physicalEndpointBaseline (1/2) (n + 1) p.val)⁻¹
  let retention : Fin (n + 2) → ℝ :=
    fun j => physicalEndpointSchedule (1/2) (n + 1) j.val
  obtain ⟨hv, hη, hηε, hε, hμ, hmass, hret, hghost⟩ :=
    actual_root_half_parameters (fun g : Fin M => P (e.symm g).val)
      (fun g => V (e.symm g).val) (n + 1) L vmin vmax hvmin hvmax
      hVmin hVmax (fun g => hMass (e.symm g).val) hsize hprime
  have hCh : 0 ≤ (Cgroup * ((J + ell : ℕ) : ℝ)) * Real.log 2 := by positivity
  have hbudget : 0 ≤ budget := by
    dsimp only [budget]
    exact add_nonneg (add_nonneg hCcoeff
      (mul_nonneg (mul_nonneg (by norm_num) hCgroup) (Real.log_nonneg hArow))) hCh
  refine ⟨hbudget, hε, ?_⟩
  intro θ code
  have hInitial : (∏ g, (∑ p, β g p / V (e.symm g).val) ^ (J + ell)) ≤
      L ^ ((Cgroup * ((J + ell : ℕ) : ℝ)) * Real.log 2) := by
    apply root_initial_mass_polynomial (zero_lt_one.trans_le hL) (J + ell)
      (fun g => ∑ p, β g p / V (e.symm g).val)
    · intro g
      exact ⟨sum_nonneg (fun p _ => (hμ g p).1.le), hmass g⟩
    · simpa only [Fintype.card_fin] using hM
  have hcross : ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (e.symm g).val) :=
    fun s g => hdis (by intro he; exact (e.symm g).property (he ▸ s.property))
  have hsqrt : Real.sqrt (1/2 : ℝ) ≤ 3/4 := by
    apply (Real.sqrt_le_iff).2
    norm_num
  exact @hbound I N M J n B P groups e inferInstance patterns C hC k V (1/2) β retention
    (9/10) hVs hsqrt i0 v vmin (fun _ => η) ε T
    (fun g => hMass (e.symm g).val) (fun g p => (hμ g p).1.le) hmass
    (fun _ => hη.le) (fun g p => (hμ g p).2)
    (fun j g => hghost j.val g) (fun _ => hηε)
    (fun j => (hret j.val).1) (fun j => (hret j.val).2.1)
    (by norm_num) (by norm_num) hv hvmin hVmin (fun j => (hret j.val).2.2.1) hT hε.le
    Hkernel hHkernel ζ K θ hK
    (fun s p hp => hP s.val p hp) (fun g p hp => hP (e.symm g).val p hp) hcross
    (fun s => hMass s.val) encode hinj L Cgroup Ccoeff
    ((Cgroup * ((J + ell : ℕ) : ℝ)) * Real.log 2) Arow vmax
    hL hCgroup hCcoeff hCh hArow hrowghost hrowedge hVmax hM hcoeff hInitial code
end Bounty
end
section
open Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_actual_root_half_prime_size :
    ∀ᶠ L : ℝ in atTop, ∀ p : ℕ,
      Real.exp (L ^ (3/10 : ℝ)) ≤ (p : ℝ) →
        2 * (2 * Nat.ceil (L ^ (13/25 : ℝ)) + 1) ≤ p := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_repeated_big_visit_density_le (alpha := 13/25) (tau := 1)
      zero_lt_one (by norm_num),
    eventually_mul_rpow_log_add_le_rpow (a := 0) (b := 3/10) (c := 1)
      (by norm_num) (by norm_num) zero_lt_one 1 (Real.log 2)]
    with L hL hlength hlog
  intro p hp
  have hlen : ((2 * Nat.ceil (L ^ (13/25 : ℝ)) + 1 : ℕ) : ℝ) ≤ L := by
    have ht := hlength (2 * (Nat.ceil (L ^ (13/25 : ℝ)) : ℝ) + 1) le_rfl
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one,
      Real.rpow_one] using ht
  have hexp : 2 * L ≤ Real.exp (L ^ (3/10 : ℝ)) := by
    calc
      2 * L = Real.exp (Real.log L + Real.log 2) := by
        rw [Real.exp_add, Real.exp_log hL,
          Real.exp_log (by norm_num : (0 : ℝ) < 2)]
        ring
      _ ≤ _ := Real.exp_le_exp.mpr (by
        simpa only [Real.rpow_zero, mul_one, one_mul] using hlog)
  exact_mod_cast (mul_le_mul_of_nonneg_left hlen
    (by norm_num : (0 : ℝ) ≤ 2)).trans (hexp.trans hp)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem actual_root_half_length_succ {L : ℝ} (hL : 0 < L) :
    (2 * Nat.ceil (L ^ (13/25 : ℝ)) - 1) + 1 =
      2 * Nat.ceil (L ^ (13/25 : ℝ)) := by
  have hceil : 0 < Nat.ceil (L ^ (13/25 : ℝ)) :=
    Nat.ceil_pos.mpr (Real.rpow_pos_of_pos hL _)
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_actual_root_half_birth_rarity
    (J ell : ℕ) (Cgroup C : ℝ) (hC : 0 ≤ C) :
    ∀ᶠ L : ℝ in atTop,
      let n := 2 * Nat.ceil (L ^ (13/25 : ℝ)) - 1
      ∀ M : ℕ, (M : ℝ) ≤ Cgroup * Real.log L →
        (Fintype.card (FullMixedCommonBirthAddress
          (fun _ : Fin M => J + ell) (Nat.ceil L)
          ((List.range (4 * (n + 1) + 1)).map
            (physicalSelectedFineTag (n + 1)))) : ℝ) ^ 2 *
          (C * Real.exp (-(L ^ (3/10 : ℝ)))) ≤
            Real.exp (-(L ^ (1/4 : ℝ))) := by
  filter_upwards [eventually_gt_atTop (0 : ℝ),
    eventually_root_birth_card_linear_cap J ell Cgroup,
    eventually_root_birth_rarity_gap C] with L hL hcount hgap
  dsimp only
  rw [actual_root_half_length_succ hL]
  intro M hM
  exact hgap _ (hcount M hM) _
    (mul_nonneg hC (Real.exp_pos _).le) le_rfl
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_root_finite_integer_encoding (α : Type*) [Fintype α] :
    ∃ encode : α → ℤ, Function.Injective encode := by
  refine ⟨fun a => ((Fintype.equivFin α) a).val, ?_⟩
  intro a b h
  apply (Fintype.equivFin α).injective
  apply Fin.ext
  exact Int.ofNat.inj h
end Bounty
end
section
open Finset Filter
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_actual_root_half_high_rank_callback {vs vmin vmax : ℝ}
    (hvs : 0 < vs) (hvmin : 0 < vmin) (hvmax : 0 ≤ vmax) (ell : ℕ) :
    ∃ Ahi : ℝ, 1 ≤ Ahi ∧
    ∀ (J T : ℕ) (Cgroup Ccoeff Arow : ℝ),
      0 ≤ Cgroup → 0 ≤ Ccoeff → 1 ≤ Arow →
      Real.exp (2 * vmax * (100 * (vmax + 1)) / (9/10 : ℝ)) ≤ Arow →
      unrestrictedEdgeRowBound (9/10) (100 * (vmax + 1)) vmin T ≤ Arow →
    ∀ᶠ L : ℝ in atTop,
      let n := 2 * Nat.ceil (L ^ (13/25 : ℝ)) - 1
      let ε := max (2 / vmin)
        (2 * vmax * (100 * (vmax + 1)) / ((9/10 : ℝ) * vmin)) *
          Real.exp (-(L ^ (3/10 : ℝ)))
      let budget := Ccoeff + 4 * Cgroup * Real.log Arow +
        (Cgroup * ((J + ell : ℕ) : ℝ)) * Real.log 2
      ∀ (I : Type) (N M : ℕ) (P : Fin N → Finset ℕ)
        (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
        [∀ z : PhysicalPrime P, NeZero z.2.val]
        (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
        (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
        (k : ℕ → I → ℤ) (V : Fin N → ℝ) (_i0 : patterns)
        (ζ : ℕ → I → ℝ)
        (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
          PhysicalAuxLabels P (C i) → ℂ),
        ∀ Hkernel : ℝ, 1 ≤ Hkernel →
        (∀ s : ↥groupsᶜ, vs ≤ V s.val) →
        (∀ g : Fin M, vmin ≤ V (e.symm g).val) →
        (∀ g : Fin M, V (e.symm g).val ≤ vmax) →
        (∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g) →
        (∀ g p, p ∈ P g → Nat.Prime p) →
        Pairwise (fun g h => Disjoint (P g) (P h)) →
        (∀ (g : Fin M) (p : P (e.symm g).val),
          Real.exp (L ^ (3/10 : ℝ)) ≤ (p.val : ℝ)) →
        (∀ (i : patterns) (g : Fin M),
          (physicalFullSharedIndices (ell := ell) (C i.val (e.symm g).val))ᶜ.card ≤ T) →
        (M : ℝ) ≤ Cgroup * Real.log L →
        (Ahi ^ groupsᶜ.card * (patterns.card : ℝ)) * Hkernel ≤ L ^ Ccoeff →
        (∀ time < n + 1, ∀ i ∈ patterns, ∀ U W aux, ‖K time i U W aux‖ ≤ Hkernel) →
        let m := Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell)
          (Nat.ceil L) ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))
        0 ≤ budget ∧ 0 < ε ∧ (m : ℝ) ≤ L ^ (6 : ℝ) ∧
          (m : ℝ) ^ 2 * ε ≤ Real.exp (-(L ^ (1/4 : ℝ))) ∧
        ∀ θ : ℝ, ∀ code : BirthForestCode m,
        ‖physicalRootForestContribution groups e patterns C hC k V (1/2) ζ K θ
          (fun (g : Fin M) (p : P (e.symm g).val) =>
            ((p.val : ℝ) * physicalEndpointBaseline (1/2) (n + 1) p.val)⁻¹)
          (fun j => physicalEndpointSchedule (1/2) (n + 1) j.val) (9/10) code‖ ≤
          L ^ (budget * (((n + 1 : ℕ) : ℝ) + 1)) * ε ^ birthForestRank code := by
  obtain ⟨Ahi, hAhi, hbound⟩ := exists_physical_root_half_high_rank_power hvs hvmin hvmax ell
  refine ⟨Ahi, hAhi, ?_⟩
  intro J T Cgroup Ccoeff Arow hCgroup hCcoeff hArow hrowghost hrowedge
  let rarity := max (2 / vmin)
    (2 * vmax * (100 * (vmax + 1)) / ((9/10 : ℝ) * vmin))
  have hrarity : 0 ≤ rarity := by
    exact le_trans (by positivity : (0 : ℝ) ≤ 2 / vmin) (le_max_left _ _)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_actual_root_half_prime_size,
    eventually_actual_root_half_birth_rarity J ell Cgroup rarity hrarity,
    eventually_root_birth_card_linear_cap J ell Cgroup]
    with L hL hsizeL hrare hcount
  intro n ε budget I N M P groups e _ patterns C hC k V i0 ζ K
    Hkernel hHkernel hVs hVmin hVmax hMass hP hdis hprime hT hM hcoeff hK m
  have hn : n + 1 = 2 * Nat.ceil (L ^ (13/25 : ℝ)) :=
    actual_root_half_length_succ (zero_lt_one.trans_le hL)
  have hsize : ∀ (g : Fin M) (p : P (e.symm g).val), 2 * (n + 2) ≤ p.val := by
    intro g p
    have hh := hsizeL p.val (hprime g p)
    have hstep : n + 2 = 2 * Nat.ceil (L ^ (13/25 : ℝ)) + 1 := by omega
    simpa only [hstep] using hh
  obtain ⟨encode, hinj⟩ := exists_root_finite_integer_encoding
    ((g : Fin M) × P (e.symm g).val)
  have hpower := @hbound I N M J n (Nat.ceil L) P groups e inferInstance patterns C hC
    k V i0 ζ K encode hinj L Cgroup Ccoeff Arow Hkernel T
    hL hCgroup hCcoeff hArow hHkernel hrowghost hrowedge hVs hVmin hVmax hMass hP hdis
    hsize hprime hT hM hcoeff hK
  refine ⟨hpower.1, hpower.2.1, ?_, ?_, hpower.2.2⟩
  · dsimp only [m]
    rw [hn]
    exact (hcount M hM).trans_eq (Real.rpow_natCast L 6).symm
  · exact hrare M hM
end Bounty
end
end
section
open scoped Topology BigOperators Classical
section
open Finset Filter
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def CandidateUniformNumberedResidueBounds (scale : ℝ) : Prop :=
  ∀ E z K : ℝ, 0 ≤ E → 0 ≤ z → 0 ≤ K →
    ∃ (m J : ℕ) (w x q : ℝ), m ≤ J ∧ 0 ≤ w ∧ 0 ≤ x ∧ 0 ≤ q ∧
    ∀ᶠ L : ℝ in atTop,
      ∀ {N : ℕ} (index : Fin N ≃ ↥(candidatePIndices scale L)),
      let P := candidateRootPools scale L index
      let V := fun g => ∑ p ∈ P g, 1/(p : ℝ)
      ∀ (probes : Fin N → Finset (Fin J)), (∀ g, (probes g).card = m) →
      ∀ r t : Finset (Fin N), ∀ hrt : Disjoint r t,
      r ⊆ candidateRootBigGroups scale L index → t ⊆ candidateRootBigGroups scale L index →
      (1/(80*Real.log 2))*Real.log L ≤ (r.card : ℝ) →
      (1/(80*Real.log 2))*Real.log L ≤ (t.card : ℝ) →
      ∀ [∀ p : PhysicalPrime P, NeZero p.2.val],
      ∀ ζ : ℝ, |ζ| ≤ L^z →
      ∀ k ∈ Icc (-(typeIIAdmissibleDeterminantBound L K : ℤ))
        (typeIIAdmissibleDeterminantBound L K : ℤ), k ≠ 0 →
      let Q := ⌊L^q⌋₊
      let patterns := (univ : Finset (RepeatedBigPrimePatternIndex (ell := 1) probes r t))
      let cuts := repeatedBigPrimePatternCut (ell := 1) probes r t
      let ζt := fun time (_ : RepeatedBigPrimePatternIndex (ell := 1) probes r t) =>
        if time % 2=0 then -ζ else ζ
      let kt := fun time (_ : RepeatedBigPrimePatternIndex (ell := 1) probes r t) =>
        if time % 2=0 then -k else k
      let Kt := fun time a u v aux => if time % 2=0 then
        (starRingEnd ℂ) (physicalRootPrimeKernel P V probes r t hrt Q (L^(-w)) (L^(-x)) a v u aux)
        else physicalRootPrimeKernel P V probes r t hrt Q (L^(-w)) (L^(-x)) a u v aux
      ‖physicalRootResidueModel V patterns cuts (1/2) ζt kt Kt
        (2*Nat.ceil (L^(13/25 : ℝ))-1)‖ ≤
        2*L^(-(E+1)*(2*Nat.ceil (L^(13/25 : ℝ)) : ℕ))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_selected_residue_bounds_of_uniform_numbered {scale : ℝ}
    (hscale : 0 < scale) (h : CandidateUniformNumberedResidueBounds scale) :
    CandidateSelectedResidueBounds scale := by
  intro E z K hE hz hK
  obtain ⟨m,J,w,x,q,hmJ,hw,hx,hq,hnum⟩ := h E z K hE hz hK
  refine ⟨J,w,x,q,hw,hx,hq,?_⟩
  filter_upwards [hnum,eventually_candidate_disjoint_big_selections hscale,
    eventually_ge_atTop (1 : ℝ)] with L hnum hselect hL
  intro S P V
  obtain ⟨r,t,hrt,hbig,hr,ht⟩ := hselect
  obtain ⟨probes,hprobes,_⟩ := exists_uniform_card_probes S hmJ
  let Q := ⌊L^q⌋₊
  refine ⟨probes,r,t,hrt,Q,hbig,Nat.floor_le (Real.rpow_nonneg (by linarith) _),?_⟩
  intro inst ζ hζ k hk hk0
  let e : S ≃ Fin S.card := Fintype.equivFinOfCardEq (Fintype.card_coe S)
  let : ∀ p : PhysicalPrime (candidateRootPools scale L e.symm), NeZero p.2.val :=
    fun p => inst ⟨e.symm p.1,p.2⟩
  have hrbig : r.map e.toEmbedding ⊆ candidateRootBigGroups scale L e.symm := by
    intro g hg
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hg
    apply (candidate_root_big_groups_mem scale L e.symm _).mpr
    simpa only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply] using hbig i (mem_union_left _ hi)
  have htbig : t.map e.toEmbedding ⊆ candidateRootBigGroups scale L e.symm := by
    intro g hg
    obtain ⟨i,hi,rfl⟩ := mem_map.mp hg
    apply (candidate_root_big_groups_mem scale L e.symm _).mpr
    simpa only [Equiv.toEmbedding_apply, Equiv.symm_apply_apply] using hbig i (mem_union_right _ hi)
  have hn := hnum e.symm (fun g => probes (e.symm g)) (fun g => hprobes _)
    (r.map e.toEmbedding) (t.map e.toEmbedding) ((disjoint_map e.toEmbedding).mpr hrt)
    hrbig htbig (by simpa only [card_map] using hr) (by simpa only [card_map] using ht)
    ζ hζ k hk hk0
  have heq := physical_root_prime_residue_model_finset_reindex S P J 1 V probes r t hrt Q
    (L^(-w)) (L^(-x)) (1/2) (fun time => if time % 2=0 then -ζ else ζ)
    (fun time => if time % 2=0 then -k else k) (2*Nat.ceil (L^(13/25 : ℝ))-1)
  dsimp only at heq
  exact (congrArg (fun z : ℂ => ‖z‖) heq).le.trans hn
end Bounty
end
section
open Filter Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem original_determinant_natAbs_le {L K : ℝ} (hL : 3 ≤ L) (hK : 0 ≤ K)
    {k : ℤ} (hk : k ∈ Icc (-(typeIIAdmissibleDeterminantBound L K : ℤ))
      (typeIIAdmissibleDeterminantBound L K : ℤ)) :
    (k.natAbs : ℝ) ≤ L ^ (K+89) := by
  have hL0 : 0 < L := by linarith
  have hkabs : |k| ≤ (typeIIAdmissibleDeterminantBound L K : ℤ) := abs_le.mpr (mem_Icc.mp hk)
  have hknat : k.natAbs ≤ typeIIAdmissibleDeterminantBound L K := by
    rw [← Int.natCast_natAbs] at hkabs
    exact_mod_cast hkabs
  calc
    _ ≤ (typeIIAdmissibleDeterminantBound L K : ℝ) := by exact_mod_cast hknat
    _ ≤ 3 * L^(K+88) := determinant_bound_le_three_rpow_public (by linarith) hK
    _ ≤ L * L^(K+88) := mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hL0.le _)
    _ = L^(K+89) := by rw [mul_comm, ← Real.rpow_add_one hL0.ne']; congr 1; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem original_alternating_schedule_bounds {L K z ζ : ℝ}
    (hL : 3 ≤ L) (hK : 0 ≤ K) (hζ : |ζ| ≤ L^z)
    {k : ℤ} (hk : k ∈ Icc (-(typeIIAdmissibleDeterminantBound L K : ℤ))
      (typeIIAdmissibleDeterminantBound L K : ℤ)) (hk0 : k ≠ 0) (time : ℕ) :
    |if time % 2=0 then -ζ else ζ| ≤ L^z ∧
      (if time % 2=0 then -k else k) ≠ 0 ∧
      ((if time % 2=0 then -k else k).natAbs : ℝ) ≤ L^(K+89) := by
  have hkn := original_determinant_natAbs_le hL hK hk
  split_ifs <;> simpa only [abs_neg, neg_ne_zero, Int.natAbs_neg] using And.intro hζ (And.intro hk0 hkn)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_original_root_length_data :
    ∀ᶠ L : ℝ in atTop,
      let n := 2*Nat.ceil (L^(13/25 : ℝ))-1
      n+1 = 2*Nat.ceil (L^(13/25 : ℝ)) ∧
      L^(1/2 : ℝ) ≤ ((n+1 : ℕ) : ℝ) ∧
      ((n+2 : ℕ) : ℝ) ≤ L ∧
      0 ≤ ∑ j ∈ range (n+2), (1-physicalEndpointSchedule (1/2) (n+1) j) ∧
      (∑ j ∈ range (n+2), (1-physicalEndpointSchedule (1/2) (n+1) j)) ≤ L ∧
      L ≤ (Nat.ceil L : ℝ) ∧ Nat.ceil L ≤ Nat.ceil (L^2) := by
  filter_upwards [eventually_ge_atTop (1 : ℝ),
    eventually_repeated_big_visit_density_le (alpha := 13/25) (tau := 1)
      zero_lt_one (by norm_num)] with L hL hlength
  intro n
  have hpow : 1 ≤ L^(13/25 : ℝ) := Real.one_le_rpow hL (by norm_num)
  have hceil : 1 ≤ Nat.ceil (L^(13/25 : ℝ)) := by
    exact_mod_cast hpow.trans (Nat.le_ceil _)
  have hn : n+1 = 2*Nat.ceil (L^(13/25 : ℝ)) := by dsimp [n]; omega
  have hn2 : ((n+2 : ℕ) : ℝ) ≤ L := by
    have hh := hlength (2*(Nat.ceil (L^(13/25 : ℝ)) : ℝ)+1) le_rfl
    rw [show n+2 = 2*Nat.ceil (L^(13/25 : ℝ))+1 by omega]
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one, Real.rpow_one] using hh
  refine ⟨hn, ?_, hn2, ?_, ?_, Nat.le_ceil _, ?_⟩
  · calc
      _ ≤ L^(13/25 : ℝ) := Real.rpow_le_rpow_of_exponent_le hL (by norm_num)
      _ ≤ (Nat.ceil (L^(13/25 : ℝ)) : ℝ) := Nat.le_ceil _
      _ ≤ ((n+1 : ℕ) : ℝ) := by rw [hn]; push_cast; nlinarith [show (0 : ℝ) ≤ (Nat.ceil (L^(13/25 : ℝ)) : ℝ) from Nat.cast_nonneg _]
  · exact physical_endpoint_damping_sum_nonneg (by norm_num) (by norm_num) (n+1)
  · exact (physical_endpoint_damping_sum_le (by norm_num) (by norm_num) (n+1)).trans
      (by push_cast at hn2 ⊢; linarith)
  · exact Nat.ceil_mono (by nlinarith)
end Bounty
end
section
open Filter Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_numbered_baseline_data {scale vmin vmax : ℝ}
    (hvmin : 0 < vmin) :
    ∀ᶠ L : ℝ in atTop,
      ∀ {N M : ℕ} (index : Fin N ≃ ↥(candidatePIndices scale L))
        (reindex : {g // g ∉ (candidateRootBigGroups scale L index)ᶜ} ≃ Fin M),
      let P := candidateRootPools scale L index
      let groups := candidateRootBigGroups scale L index
      CandidateNumberedPoolBounds scale L vmin vmax P groups reindex →
      let n := 2*Nat.ceil (L^(13/25 : ℝ))-1
      let V := fun i => ∑ p ∈ P i, 1/(p : ℝ)
      let beta := fun (g : Fin M) (p : P (reindex.symm g).val) =>
        ((p.val : ℝ)*physicalEndpointBaseline (1/2) (n+1) p.val)⁻¹ / V (reindex.symm g).val
      (∀ (g : Fin M) (p : P (reindex.symm g).val), 2*(n+2) ≤ p.val) ∧
      (∀ (g : Fin M) (p : P (reindex.symm g).val),
        1/2 ≤ physicalEndpointBaseline (1/2) (n+1) p.val ∧
          physicalEndpointBaseline (1/2) (n+1) p.val ≤ 1) ∧
      (∀ g p, 0 < beta g p) ∧ (∀ g, (∑ p, beta g p) ≤ 2) ∧
      ∀ J : ℕ, (∏ g, (∑ p, beta g p)^(J+1)) ≤ (2 : ℝ)^((J+1)*M) := by
  filter_upwards [eventually_original_root_length_data,
    eventually_mul_rpow_le_exp_rpow 1 2 (c := (1/4 : ℝ)) (by norm_num)] with L hlen hexp
  intro N M index reindex P groups hd n V beta
  have hsize : ∀ (g : Fin M) (p : P (reindex.symm g).val), 2*(n+2) ≤ p.val := by
    intro g p
    have hlow := hd.big_lower g p.val p.property
    have hn : ((n+2 : ℕ) : ℝ) ≤ L := hlen.2.2.1
    simp only [Real.rpow_one] at hexp
    have hh : (2 : ℝ)*((n+2 : ℕ) : ℝ) ≤ (p.val : ℝ) := by linarith
    exact_mod_cast hh
  have hbase : ∀ (g : Fin M) (p : P (reindex.symm g).val),
      1/2 ≤ physicalEndpointBaseline (1/2) (n+1) p.val ∧
        physicalEndpointBaseline (1/2) (n+1) p.val ≤ 1 := by
    intro g p
    exact physical_endpoint_baseline_bounds (by norm_num) (by norm_num) (n+1) p.val
      (hd.prime _ p.val p.property).pos (by simpa only [Nat.add_assoc] using hsize g p)
  have hpos : ∀ g p, 0 < beta g p := by
    intro g p
    exact physical_endpoint_beta_pos (P := fun g : Fin M => P (reindex.symm g).val) (fun g : Fin M => V (reindex.symm g).val)
      (1/2) (n+1) (by norm_num) (by norm_num) g
      (hvmin.trans_le (hd.mass_lower _)) p (hd.prime _ p.val p.property).pos (by simpa only [Nat.add_assoc] using hsize g p)
  have hmass : ∀ g, (∑ p, beta g p) ≤ 2 := by
    intro g
    exact (physical_endpoint_beta_mass_bounds (P := fun g : Fin M => P (reindex.symm g).val) (fun g : Fin M => V (reindex.symm g).val)
      (1/2) (n+1) (by norm_num) (by norm_num) g
      (hvmin.trans_le (hd.mass_lower _)) rfl
      (fun p => (hd.prime _ p.val p.property).pos) (by simpa only [Nat.add_assoc] using hsize g)).2
  refine ⟨hsize,hbase,hpos,hmass,?_⟩
  intro J
  calc
    _ ≤ ∏ _g : Fin M, (2 : ℝ)^(J+1) := by
      apply Finset.prod_le_prod₀
      · intro g _
        exact pow_nonneg (sum_nonneg (fun p _ => (hpos g p).le)) _
      · intro g _
        exact pow_le_pow_left₀ (sum_nonneg (fun p _ => (hpos g p).le)) (hmass g) _
    _ = _ := by simp only [prod_const, card_univ, Fintype.card_fin, ← pow_mul]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_numbered_group_card {scale : ℝ} (hscale : 0 < scale) :
    ∀ᶠ L : ℝ in atTop, ∀ {N : ℕ} (_index : Fin N ≃ ↥(candidatePIndices scale L)),
      (N : ℝ) ≤ (2/(5*Real.log 2))*Real.log L ∧
      ∀ groups : Finset (Fin N),
        (Fintype.card ↥groupsᶜ : ℝ) ≤ (2/(5*Real.log 2))*Real.log L := by
  obtain ⟨v,V,_,_,hp⟩ := exists_candidate_P_pool_bounds hscale
  filter_upwards [hp] with L hp
  intro N index
  have hcard : N = (candidatePIndices scale L).card := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_congr index
  have hn : (N : ℝ) ≤ (2/(5*Real.log 2))*Real.log L := by
    rw [hcard]
    exact hp.2.2.2.1
  refine ⟨hn,?_⟩
  intro groups
  apply le_trans _ hn
  have hh : Fintype.card ↥groupsᶜ ≤ N := by
    simpa only [Fintype.card_coe, Fintype.card_fin] using card_le_univ groupsᶜ
  exact_mod_cast hh
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_numbered_prime_data {scale K : ℝ}
    (hscale : 0 < scale) (hK : 0 ≤ K) :
    ∀ᶠ L : ℝ in atTop,
      ∀ {N M : ℕ} (index : Fin N ≃ ↥(candidatePIndices scale L))
        (reindex : {g // g ∉ (candidateRootBigGroups scale L index)ᶜ} ≃ Fin M),
      let P := candidateRootPools scale L index
      (∀ (g : Fin M) (p : P (reindex.symm g).val),
        Real.exp (L^(3/10 : ℝ)) ≤ (p.val : ℝ)) ∧
      ∀ k ∈ Icc (-(typeIIAdmissibleDeterminantBound L K : ℤ))
        (typeIIAdmissibleDeterminantBound L K : ℤ), k ≠ 0 →
      ∀ time (g : Fin N) p, p ∈ P g → ¬ (p : ℤ) ∣ (if time % 2=0 then -k else k) := by
  obtain ⟨_,_,_,_,hbig⟩ := eventually_candidate_P_groups
    (α := (3/10 : ℝ)) (β := (2/5 : ℝ)) hscale (by norm_num) (by norm_num) (by norm_num)
  filter_upwards [hbig,eventually_candidate_root_prime_avoidance hscale hK] with L hb hk
  intro N M index reindex P
  refine ⟨?_,?_⟩
  · intro g p
    have hg : (index (reindex.symm g).val).val ∈ candidateBigPIndices scale L := by
      apply (candidate_root_big_groups_mem scale L index _).mp
      simpa only [mem_compl, not_not] using (reindex.symm g).property
    exact ((hb.2.2.2 _ hg).2.2 p.val p.property).2.1.le
  · intro k hmem hk0 time g p hp
    have hh := hk (index g).val (index g).property p hp k hmem hk0
    split_ifs <;> simpa only [dvd_neg] using hh
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_root_full_kernel_envelope
    {L a q x : ℝ} (hL : 2 ≤ L) (ha : 0 ≤ a) (hq : 0 ≤ q) (hx : 0 ≤ x)
    {N J ell : ℕ} (hN : (N : ℝ) ≤ a*Real.log L)
    (P : Fin N → Finset ℕ) (V : Fin N → ℝ)
    (probes : Fin N → Finset (Fin J)) (r t : Finset (Fin N)) (hrt : Disjoint r t)
    (Q : ℕ) (hQ : (Q : ℝ) ≤ L^q) (h : ℝ) :
    let C := (J : ℝ)*a*Real.log 2+4*q+2*x+1
    let H := repeatedBigFamilyEnvelope N J Q (L^(-x))
    0 ≤ C ∧ 1 ≤ H ∧ H ≤ L^C ∧
      ∀ time (i : RepeatedBigPrimePatternIndex (ell := ell) probes r t) U W aux,
        ‖if time % 2=0 then
          (starRingEnd ℂ) (physicalRootPrimeKernel P V probes r t hrt Q h (L^(-x)) i W U aux)
          else physicalRootPrimeKernel P V probes r t hrt Q h (L^(-x)) i U W aux‖ ≤ H := by
  intro C H
  have hL0 : 0 < L := by linarith
  have henv (Q' : ℕ) (ξ : ℝ) (hQ' : (Q' : ℝ) ≤ L^q) (hξ : L^(-x) ≤ ξ) :
      repeatedBigFamilyEnvelope N J Q' ξ ≤ L^C := by
    calc
      _ ≤ 2*L^((J : ℝ)*a*Real.log 2+4*q+2*x) :=
        repeated_big_family_envelope_le N J Q' (by linarith) ha hq hx hN hQ' hξ
      _ ≤ L*L^((J : ℝ)*a*Real.log 2+4*q+2*x) :=
        mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hL0.le _)
      _ = L^C := by rw [mul_comm, ← Real.rpow_add_one hL0.ne']
  refine ⟨by dsimp [C]; positivity, repeated_big_family_envelope_ge_one N J Q _,
    henv Q _ hQ le_rfl, ?_⟩
  intro time i U W aux
  simpa only [Fintype.card_fin] using physical_root_alternating_prime_kernel_norm_le_family
    P V probes r t hrt Q h (L^(-x)) (Real.rpow_pos_of_pos hL0 _) time i U W aux
end Bounty
end
section
open Filter Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_uniform_numbered_residue_bounds {scale : ℝ} (hscale : 0 < scale) :
    CandidateUniformNumberedResidueBounds scale := by
  intro Et z K hEt hz hK
  obtain ⟨vmin,vmax,hvmin,hvmax,hpool,horder⟩ :=
    exists_candidate_numbered_edge_parameter_order hscale
  obtain ⟨A,Cbad,hA,hCbad,horder⟩ := horder (K+89)
  obtain ⟨hG,hgain,E,m,D,hE,hm,hD,hgap,hDgap,hq,hw,hx,hC,hCa,hCv,hJ⟩ :=
    horder Et z 1 hEt hz zero_le_one
  let a : ℝ := 2/(5*Real.log 2)
  let u := 100*(vmax+1)
  let Kghost := physicalGhostUniformEnergyBound (9/10) vmax u
  let Cv := max 0 (candidateMixedRareCostExponent 1 Kghost)
  let G := Et+1+Cv+2
  let κ := a*Real.log (primeFiberFactorBound vmin m)
  let A₀ := D+2*((1/2 : ℝ)+1/2+1)
  let q := 2*κ+((1/2 : ℝ)+1/2+1)+2*A₀+3
  let w := 4*q+max z q+A₀+2
  let x := ((1/2 : ℝ)+1/2+w+2)+2*A₀+2
  let C := (m : ℝ)*a*Real.log 2+4*q+2*x+1
  let Kedge := unrestrictedEdgeEnergyBound (9/10) u vmin vmax (1+m)
  let Ca := max 0 (C+candidateMixedRareCostExponent Cbad Kedge)
  have hG0 : 0 ≤ G := hG
  have hCa0 : 0 ≤ Ca := hCa
  have hGC0 : 0 ≤ G+Ca := add_nonneg hG0 hCa0
  obtain ⟨J,hJ,hCh,hbudget⟩ := hJ 0
  let Ch := max 0 (candidateMixedRareCostExponent 1 ((2 : ℝ)^(2*(J+1))))
  have hmJ : m ≤ J := (le_max_left _ _).trans hJ
  obtain ⟨Ahi,hAhi,hhigh⟩ := exists_actual_root_half_high_rank_callback hvmin hvmin hvmax.le 1
  let PG := (m : ℝ)*a*Real.log 2+1
  let HG := (J : ℝ)*a*Real.log 2+4*q+2*x+1
  let Ccoeff := a*Real.log Ahi+PG+HG
  let Arow := max 1 (max (Real.exp (2*vmax*u/(9/10 : ℝ)))
    (unrestrictedEdgeRowBound (9/10) u vmin (1+m)))
  let budget := Ccoeff+4*a*Real.log Arow+(a*((J+1 : ℕ) : ℝ))*Real.log 2
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hPG : 0 ≤ PG := by dsimp [PG]; positivity
  have hHG : 0 ≤ HG := by dsimp [HG]; positivity
  have hCcoeff : 0 ≤ Ccoeff := by
    exact add_nonneg (add_nonneg (mul_nonneg ha (Real.log_nonneg hAhi)) hPG) hHG
  have hArow : 1 ≤ Arow := le_max_left _ _
  have hrowghost : Real.exp (2*vmax*u/(9/10 : ℝ)) ≤ Arow :=
    (le_max_left _ _).trans (le_max_right _ _)
  have hrowedge : unrestrictedEdgeRowBound (9/10) u vmin (1+m) ≤ Arow :=
    (le_max_right _ _).trans (le_max_right _ _)
  have hb : 0 ≤ budget := by
    exact add_nonneg (add_nonneg hCcoeff
      (mul_nonneg (mul_nonneg (by norm_num) ha) (Real.log_nonneg hArow)))
      (mul_nonneg (mul_nonneg ha (Nat.cast_nonneg _)) (by positivity))
  have hu : 1 < u := by dsimp [u]; linarith
  have hmodel := eventually_physical_root_residue_of_edge_costs_and_cap
    (budget := budget) (E := Et) (G := G) (Cv := Cv) (Ca := Ca) (Ch := Ch)
    (q := (1/2 : ℝ)) (vs := vmin) (ρ := (9/10 : ℝ)) (v := u)
    (vmin := vmin) (vmax := vmax) (CG := a) (PG := PG) (HG := HG)
    hb hEt (add_nonneg hGC0 (by norm_num)) hgain (by norm_num) (by norm_num) hvmin
    (by norm_num) (by norm_num) hu hvmin ha hPG hHG J 1 (1+m)
  refine ⟨m,J,w,x,q,hmJ,hw,hx,hq,?_⟩
  filter_upwards [hbudget,hpool,hmodel,
    hhigh J (1+m) a Ccoeff Arow ha hCcoeff hArow hrowghost hrowedge,
    eventually_original_root_length_data,
    eventually_candidate_numbered_baseline_data (scale := scale) (vmax := vmax) hvmin,
    eventually_candidate_numbered_group_card hscale,
    eventually_candidate_numbered_prime_data hscale hK,
    eventually_ge_atTop (3 : ℝ)] with L hbudget hpool hmodel hhigh hlength hbase hcount hprime hL
  intro N index P V probes hprobes rN tN hrtN hrN htN hrsize htsize inst ζ hζ k hk hk0
  let groups := candidateRootBigGroups scale L index
  let M := groups.card
  let reindex : {g // g ∉ groupsᶜ} ≃ Fin M :=
    Fintype.equivFinOfCardEq (by simp only [mem_compl, not_not, Fintype.card_coe, M])
  have hd := hpool index reindex
  obtain ⟨r,t,hr,ht,hrcard,htcard,hrt⟩ :=
    physical_reindexed_big_subsets_pullback groups reindex rN tN hrN htN hrtN
  subst rN
  subst tN
  let f := physicalReindexedBigEmbedding (fun g => g ∈ groupsᶜ) reindex
  let I := RepeatedBigPrimePatternIndex (ell := 1) probes (r.map f) (t.map f)
  let patterns : Finset I := univ
  let cuts := repeatedBigPrimePatternCut (ell := 1) probes (r.map f) (t.map f)
  have hcut : ∀ i : patterns, ∀ s : ↥groupsᶜ, cuts i.val s.val = ∅ :=
    fun i s => physical_root_prime_full_pattern_small_cut groups reindex probes r t i.val s
  let n := 2*Nat.ceil (L^(13/25 : ℝ))-1
  let Q := ⌊L^q⌋₊
  let ζt := fun time => if time % 2=0 then -ζ else ζ
  let kt := fun time => if time % 2=0 then -k else k
  let ζroot := fun time (_ : I) => ζt time
  let kroot := fun time (_ : I) => kt time
  let Kt := fun time (i : I) (U W : PhysicalMarkLists P J 1) (aux : PhysicalAuxLabels P (cuts i)) =>
    if time % 2=0 then
      (starRingEnd ℂ) (physicalRootPrimeKernel P V probes (r.map f) (t.map f)
        ((disjoint_map f).mpr hrt) Q (L^(-w)) (L^(-x)) i W U aux)
      else physicalRootPrimeKernel P V probes (r.map f) (t.map f)
        ((disjoint_map f).mpr hrt) Q (L^(-w)) (L^(-x)) i U W aux
  let baseline := fun p : PhysicalPrime P => physicalEndpointBaseline (1/2) (n+1) p.2.val
  let b := Nat.ceil L
  let B := max (physicalPrimeGroups P groups).card b
  let Hkernel := repeatedBigFamilyEnvelope N J Q (L^(-x))
  let eps := max (2/vmin) (2*vmax*u/((9/10 : ℝ)*vmin))*Real.exp (-(L^(3/10 : ℝ)))
  let Afore := L^(budget*(((n+1 : ℕ) : ℝ)+1))
  let Hinitial := (2 : ℝ)^((J+1)*M)
  let F := repeatedBigFamilyEnvelope M m Q (L^(-x))
  let decay := A^groupsᶜ.card*(L^(-E)+2*F*Real.sqrt ((b : ℝ)/(((J+1).choose 1)^groupsᶜ.card : ℕ))*Real.sqrt (Kedge^M))
  let excess := max decay (F*Cbad^groupsᶜ.card*Real.sqrt (Kedge^M))
  have hL0 : 0 < L := by linarith
  have hL2 : 2 ≤ L := by linarith
  have hn : n+1 = 2*Nat.ceil (L^(13/25 : ℝ)) := hlength.1
  have hv : ∀ g, 0 < V g := fun g => hvmin.trans_le (hd.mass_lower g)
  have hMass : ∀ g, ∑ p ∈ P g, 1/(p : ℝ) = V g := fun _ => rfl
  have hN : (N : ℝ) ≤ a*Real.log L := (hcount index).1
  have hsmall : (Fintype.card ↥groupsᶜ : ℝ) ≤ a*Real.log L := (hcount index).2 groups
  have hQ : (Q : ℝ) ≤ L^q := Nat.floor_le (Real.rpow_nonneg hL0.le _)
  have hkernel := candidate_root_full_kernel_envelope (ell := 1) hL2 ha hq hx hN P V probes
    (r.map f) (t.map f) ((disjoint_map f).mpr hrt) Q hQ (L^(-w))
  have hHkernel : 1 ≤ Hkernel := hkernel.2.1
  have hHkernelPow : Hkernel ≤ L^HG := hkernel.2.2.1
  have hKbound : ∀ time < n+1, ∀ i ∈ patterns, ∀ U W aux, ‖Kt time i U W aux‖ ≤ Hkernel :=
    fun time _ i _ U W aux => hkernel.2.2.2 time i U W aux
  have hpatterns : (Fintype.card ↥patterns : ℝ) ≤ L^PG := by
    simpa only [patterns, Fintype.card_coe, card_univ] using repeated_big_prime_pattern_card_power
      (ell := 1) probes (r.map f) (t.map f) ((disjoint_map f).mpr hrt)
      (fun g => (hprobes g).le) hL2 ha (by simpa only [Fintype.card_fin] using hN)
  have hcoeff : (Ahi^groupsᶜ.card*(patterns.card : ℝ))*Hkernel ≤ L^Ccoeff := by
    simpa only [patterns, card_univ, Fintype.card_coe] using root_prime_high_rank_coefficient_power
      (ell := 1) probes (r.map f) (t.map f) ((disjoint_map f).mpr hrt)
      (fun g => (hprobes g).le) groupsᶜ.card hL2 ha hAhi (zero_le_one.trans hHkernel)
      (by simpa only [Fintype.card_fin] using hN)
      (by simpa only [Fintype.card_coe] using hsmall) hHkernelPow
  have hT : ∀ (i : patterns) (g : Fin M),
      (physicalFullSharedIndices (ell := 1) (cuts i.val (reindex.symm g).val))ᶜ.card ≤ 1+m := by
    intro i g
    rw [physical_full_unshared_indices_card]
    exact Nat.add_le_add_left (repeated_big_prime_pattern_cut_card_le probes (r.map f) (t.map f)
      (fun g => (hprobes g).le) i.val (reindex.symm g).val) 1
  have hrare := hhigh I N M P groups reindex patterns cuts hcut kroot V
    ⟨Sum.inl (), mem_univ _⟩ ζroot Kt Hkernel hHkernel
    (fun s => hd.mass_lower s.val) (fun g => hd.mass_lower _) (fun g => hd.mass_upper _)
    hMass hd.prime hd.disjoint (hprime index reindex).1 hT hd.big_card_le hcoeff hKbound
  have hbas := hbase index reindex hd
  let : ∀ g (p : P (reindex.symm g).val), NeZero p.val :=
    fun g p => inst ⟨(reindex.symm g).val,p⟩
  let : ∀ z : PhysicalPrime (fun s : ↥groupsᶜ => P s.val), NeZero z.2.val :=
    fun z => inst ⟨z.1.val,z.2⟩
  let hPs := fun (s : ↥groupsᶜ) p hp => hd.prime s.val p hp
  let hPb := fun (g : Fin M) p hp => hd.prime (reindex.symm g).val p hp
  have hcross : ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (reindex.symm g).val) :=
    fun s g => hd.disjoint (by intro he; exact (reindex.symm g).property (he ▸ s.property))
  obtain ⟨encode,hinj⟩ := exists_root_finite_integer_encoding ((g : Fin M) × P (reindex.symm g).val)
  have hcost := hbudget.1 (N := N) (M := M) (n := n) (B := b) index reindex hPs hPb hcross
    probes (fun g => hprobes _) r t hrt
    (by simpa only [card_map] using hrsize) (by simpa only [card_map] using htsize)
    ζt kt
  have hsmallcard : groupsᶜ.card = (candidateSmallPIndices scale L).card := hd.small_card
  have hnum := hbudget.2.2.2 b hlength.2.2.2.2.2.2
  have hdecay : decay ≤ L^(-G) := by
    simpa only [decay,F,Kedge,b,hsmallcard,hd.big_card] using hnum.1
  have hexcess : excess ≤ L^Ca := by
    simpa only [excess,decay,F,Kedge,b,hsmallcard,hd.big_card] using hnum.2.1
  have hvisit : Real.sqrt (Kghost^M) ≤ L^Cv := by simpa only [hd.big_card] using hnum.2.2.1
  have hinitial : Hinitial ≤ L^Ch := by simpa only [Hinitial,hd.big_card] using hnum.2.2.2
  have hghost := physical_endpoint_half_low_rank_ghost_budgets hvmax.le (n+1)
  have hghost2 := physical_endpoint_half_ghost_budgets hvmax.le (n+1)
  have hresult := hmodel I N M b B P groups reindex V patterns cuts hcut ζroot kroot Kt hv hd.prime hd.disjoint
    (fun time _ i _ g p hp => (hprime index reindex).2 k hk hk0 time g p hp)
    baseline (fun p _ => rfl) (le_max_left _ _) encode hinj
    (fun p hp => by
      have hg : p.1 ∉ groupsᶜ := by simpa only [mem_compl, not_not] using hp
      have hh := hbas.1 (reindex ⟨p.1,hg⟩)
      change ∀ p' : P (reindex.symm (reindex ⟨p.1,hg⟩)).val, 2*(n+2) ≤ p'.val at hh
      rw [reindex.symm_apply_apply] at hh
      exact hh p.2)
    hlength.2.1 hrare.2.2.1 Hinitial Afore eps
    (by positivity) hinitial (Real.rpow_nonneg hL0.le _) le_rfl hrare.2.1.le hrare.2.2.2.1
    decay excess hbas.2.2.1 hbas.2.2.2.1 (fun g => hd.mass_upper _)
    (fun _ => rfl)
    (fun j => (physical_endpoint_schedule_unit (by norm_num) (by norm_num) (n+1) j.val).1)
    (fun j => (physical_endpoint_schedule_unit (by norm_num) (by norm_num) (n+1) j.val).2)
    (fun j => (hghost.2 j.val).1)
    (fun j g => (hghost.2 j.val).2 _ (hv _).le (hd.mass_upper _))
    hGC0 hdecay hexcess hvisit (hbas.2.2.2.2 J)
    (fun θ _ code ν j F hF => physical_root_projected_prime_edge_memory_symmetric
      groups reindex V probes r t hrt Q (L^(-w)) (L^(-x)) ζt kt θ
      (fun g p => baseline ⟨(reindex.symm g).val,p⟩) (9/10) hPs hPb hcross
      (1/2) (fun j => physicalEndpointSchedule (1/2) (n+1) j.val) code encode ν j F hF)
    (fun θ _ code ν j F hF => (hcost θ
      (fun j => (original_alternating_schedule_bounds hL hK hζ hk hk0 (n-j.val)).1)
      (fun j => (original_alternating_schedule_bounds hL hK hζ hk hk0 (n-j.val)).2.1)
      (fun j => (original_alternating_schedule_bounds hL hK hζ hk hk0 (n-j.val)).2.2)
      (fun g p => baseline ⟨(reindex.symm g).val,p⟩)
      (∑ j ∈ range (n+2), (1-physicalEndpointSchedule (1/2) (n+1) j))
      hlength.2.2.2.1 (by simpa only [Real.rpow_one] using hlength.2.2.2.2.1)
      (fun _ _ => rfl) hbas.2.1
      (fun j => physicalEndpointSchedule (1/2) (n+1) j.val) code encode ν).2.2 j F hF)
    (fun θ _ code _ => hrare.2.2.2.2 θ code)
    hlength.2.2.2.2.2.1 (le_max_right _ _) hsmall hd.big_card_le hpatterns
    (fun s => hd.mass_lower s.val) hMass (fun g => hd.mass_lower _)
    (fun j g => (hghost2.2 j.val).2 _ (hv _).le (hd.mass_upper _)) hT Hkernel hHkernel hHkernelPow hKbound
  have hn' : 2*Nat.ceil (L^(13/25 : ℝ))-1+1 = 2*Nat.ceil (L^(13/25 : ℝ)) := hn
  simpa only [hn',neg_mul] using hresult
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_selected_residue_bounds {scale : ℝ} (hscale : 0 < scale) :
    CandidateSelectedResidueBounds scale :=
  candidate_selected_residue_bounds_of_uniform_numbered hscale
    (candidate_uniform_numbered_residue_bounds hscale)
end Bounty
end
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem target : (True ↔ Filter.Tendsto
  (fun x : ℝ => Real.log (Erdos1057.carmichaelCounting x) / Real.log x)
  Filter.atTop (nhds 1)) := by
  apply WeakZeroFree.target_of_selected_residue_bounds
  intro c hc
  exact candidate_selected_residue_bounds hc
end Bounty
end
