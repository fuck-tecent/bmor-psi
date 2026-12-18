import Conjectures.Erdos.P1057.Part014

section
namespace Bounty
open scoped Topology BigOperators
section
section
variable
  {ι : Type*}
  (S : Finset ι)
  (t : ι → ℤ)
  (hinj : Set.InjOn t S)
  (A : ℤ)
  (V N : ℕ)
  (ht : ∀ i ∈ S, A ≤ t i ∧ t i ≤ A + (V : ℤ))
include ι S t hinj A V N ht
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rational_phase_interval_row_sum_le_of_pos
    {u : ℤ} {r : ℕ} (hr : 0 < r) (hcop : (r : ℤ).gcd u = 1)
    {β : ℝ} (hβ : |β| ≤ 1 / (r : ℝ) ^ 2) (base : ℝ) :
    (∑ i ∈ S, circleGeometricBound N (((u : ℝ) / r + β) * t i - base)) ≤
      (1 + 3 * (V : ℝ) / r) *
        (2 * (N : ℝ) + 2 * (r : ℝ) * (1 + Real.log r)) := by
  by_cases hr1 : r = 1
  · subst r
    have hb := integer_interval_trivial_circle_row S t hinj A V N ht
      (fun i => ((u : ℝ) / 1 + β) * t i - base)
    simp only [Nat.cast_one, div_one, Real.log_one] at hb ⊢
    have hprod : 0 ≤ (V : ℝ) * (N : ℝ) := by positivity
    nlinarith
  · exact rational_phase_interval_row_sum_le S t hinj A V N ht (by omega) hcop hβ base
end
end
section
open Finset Filter
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_Q_weight_le_roughDivisors_of_present {c L : ℝ} {r jStar : ℕ}
    (hcL : 0 ≤ c * L) (hr : 0 < r) (hj : jStar ∈ candidateQIndices c L)
    (hband : (candidateQBand (c * L) jStar).Nonempty)
    {n : ℕ} (hn : n ≠ 0) :
    candidateQWeight c L r jStar n ≤
      ((roughDivisors (Real.exp (Real.sqrt L)) n).card : ℝ) := by
  classical
  obtain ⟨q0, hq0⟩ := hband
  let P := fun j : candidateQIndices c L => candidateQBand (c * L) j.val
  let R := candidateRoughBand c L jStar
  let e := candidateRoughSlot c L r jStar hr hj
  have heq : candidateQSlotChoices c L r jStar = oneExceptionPrimeChoices P R e := by
    exact candidate_Q_choices_eq_single_rough c L r jStar hr hj
  have h := one_exception_ordered_slot_weight_le P R r e
    (fun _ _ hp => (mem_filter.mp hp).2) (candidate_Q_group_disjoint hcL)
    (fun _ hd => (roughBand_pos hd).ne') q0 hq0 n
  rw [candidateQWeight, heq]
  have h' : orderedSlotWeight (oneExceptionPrimeChoices P R e)
      ((r.factorial : ℝ)^(candidateQIndices c L).card) n ≤
        ((R.filter (fun d => d ∣ n)).card : ℝ) := by
    simpa only [Fintype.card_coe] using h
  refine h'.trans ?_
  exact Nat.cast_le.mpr (roughBand_divisor_filter_card_le hn)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_Q_weight_le_roughDivisors {c : ℝ} {r : ℕ}
    (hc : 0 < c) (hr : 0 < r) :
    ∀ᶠ L : ℝ in atTop, ∀ jStar n : ℕ,
      candidateQWeight c L r jStar n ≤ ((roughDivisors (Real.exp (Real.sqrt L)) n).card : ℝ) := by
  filter_upwards [eventually_candidateQBand_nonempty hc, eventually_ge_atTop (0 : ℝ)] with L hb hL
  intro jStar n
  by_cases hn : n = 0
  · subst n
    rw [candidate_Q_weight_zero_at_zero]
    positivity
  · by_cases hj : jStar ∈ candidateQIndices c L
    · exact candidate_Q_weight_le_roughDivisors_of_present (mul_nonneg hc.le hL) hr hj (hb jStar hj) hn
    · exact (candidate_Q_weight_le_one_of_rough_absent (mul_nonneg hc.le hL) hj n).trans
        (by exact_mod_cast one_le_roughDivisors_card (Real.exp (Real.sqrt L)) hn)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_Q_weight_le_divisors {c : ℝ} {r : ℕ}
    (hc : 0 < c) (hr : 0 < r) :
    ∀ᶠ L : ℝ in atTop, ∀ jStar n : ℕ,
      candidateQWeight c L r jStar n ≤ (n.divisors.card : ℝ) := by
  filter_upwards [eventually_candidate_Q_weight_le_roughDivisors hc hr] with L hL
  intro jStar n
  refine (hL jStar n).trans ?_
  exact_mod_cast card_filter_le n.divisors (fun d => ∀ p ∈ d.primeFactors, Real.exp (Real.sqrt L) ≤ (p : ℝ))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem wide_window_nat_le_exp_twice {L : ℝ} (hL : Real.log 16 ≤ L)
    {n : ℕ} (hn : (n : ℝ) ≤ 16 * Real.exp L) : (n : ℝ) ≤ Real.exp (2 * L) := by
  have h16 : (16 : ℝ) ≤ Real.exp L :=
    (Real.log_le_iff_le_exp (by norm_num : (0 : ℝ) < 16)).mp hL
  calc
    _ ≤ 16 * Real.exp L := hn
    _ ≤ Real.exp L * Real.exp L := mul_le_mul_of_nonneg_right h16 (Real.exp_pos _).le
    _ = Real.exp (2 * L) := by rw [← Real.exp_add]; congr 1; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_Q_weight_le_exp_sqrt {c : ℝ} {r : ℕ}
    (hc : 0 < c) (hr : 0 < r) :
    ∀ᶠ L : ℝ in atTop, ∀ jStar n : ℕ, (n : ℝ) ≤ 16 * Real.exp L →
      candidateQWeight c L r jStar n ≤ Real.exp ((2 * Real.log 2) * Real.sqrt L) := by
  filter_upwards [eventually_candidate_Q_weight_le_roughDivisors hc hr,
    eventually_ge_atTop (Real.log 16), eventually_gt_atTop (0 : ℝ)] with L hq hlarge hL
  intro jStar n hn
  by_cases hn0 : n = 0
  · subst n
    rw [candidate_Q_weight_zero_at_zero]
    exact (Real.exp_pos _).le
  · exact (hq jStar n).trans (roughDivisors_card_le_exp_sqrt hL hn0 (wide_window_nat_le_exp_twice hlarge hn))
end
section
open Finset
open scoped Classical
section PhysicalPath
variable {G : Type*} [Fintype G] {P : G → Finset ℕ} {J ell n : ℕ}
  (C : Fin n → G → Finset (Fin J)) (aux : ∀ j, PhysicalAuxLabels P (C j))
  (k : Fin n → ℤ) (x : Fin (n + 1) → PhysicalState P J ell)
  (hadm : ∀ j : Fin n, physicalAdmissible (C j) (aux j) (k j) (x j.castSucc) (x j.succ))
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h))) (g : G)
  (hk : ∀ j : Fin n, ∀ s, ¬ (((x j.castSucc).2.val g s).val : ℤ) ∣ k j)
  (β : ↥(P g) → ℝ) (η : Fin (n + 1) → ℝ) (V ρ : ℝ) (hV : V ≠ 0) (cap : ℕ)
variable [∀ p : ↥(P g), NeZero p.val]
end PhysicalPath
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_phase_activity_permute {G : Type*}
    {P : G → Finset ℕ} {J ell : ℕ} (σ : PhysicalPermutations G J ell)
    (L : PhysicalMarkLists P J ell) (g : G) :
    physicalGroupPhaseActivity (physicalPermuteLabels σ L) g =
      physicalGroupPhaseActivity L g := by
  funext p
  simp only [physicalGroupPhaseActivity, physical_group_marks_permute]
section Edge
variable {G : Type*} [Fintype G] {P : G → Finset ℕ} {J ell : ℕ}
  (C : G → Finset (Fin J)) (aux : PhysicalAuxLabels P C) (k : ℤ)
  (σ τ : PhysicalPermutations G J ell) {x y : PhysicalState P J ell}
  (hadm : physicalAdmissible C aux k
    (physicalPermutationEquiv σ x) (physicalPermutationEquiv τ y))
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h))) (g : G)
  (hk : ∀ s, ¬ ((x.2.val g s).val : ℤ) ∣ k)
  (β : ↥(P g) → ℝ) (ρ V : ℝ) (cap : ℕ)
end Edge
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_hybrid_symmetric_pattern_norm_le {I S G : Type*}
    [Fintype I] [Fintype S] [Fintype G]
    {Ps : S → Finset ℕ} {Pb : G → Finset ℕ} {J ell : ℕ} {N : G → ℕ}
    (Vb : G → ℝ) (hV : ∀ g, 0 ≤ Vb g) (b : ∀ g, Pb g → ℝ) (hb : ∀ g q, 0 ≤ b g q)
    (C : I → G → Finset (Fin J)) (ζ θ : ℝ) (k : ℤ) (p : FixedOrderedMemoryLabels Pb N)
    [∀ q : PhysicalPrime Ps, NeZero q.2.val] [∀ g j, NeZero (p g j).val]
    (K : ∀ i, RepeatedBigLists Pb J ell → RepeatedBigLists Pb J ell → PhysicalAuxLabels Pb (C i) → ℂ)
    (d : PhysicalSharedLists Ps J) (M : ℝ) (hM : 0 ≤ M)
    (hblock : ∀ (Θ : ℝ) (v : RepeatedBigLists Pb J ell → ℂ), v ∈ repeatedBigSymmetricSubspace →
      cleanActiveNorm (repeatedBigActiveMass Vb b)
        (repeatedBigSymmetrizeLinear (fun source => ∑ target,
          (∑ i, ∑ aux, repeatedBigKernel Vb b (C i) ζ (K i) aux source target *
            physicalReturnPhase Θ (repeatedBigD (C i) source aux)) * v target)) ≤
          M * cleanActiveNorm (repeatedBigActiveMass Vb b) v)
    (f : RepeatedBigLists Pb J ell → (PhysicalResidues Ps × FixedOrderedResidues p) → ℂ) :
    cleanWeightedNorm (repeatedBigActiveMass Vb b) (cleanActiveMap repeatedBigSymmetrizeLinear
        (cleanHybridPatternCoreAction Vb b C ζ θ k p K d (cleanActiveMap repeatedBigSymmetrizeLinear f))) ≤
      M * cleanWeightedNorm (repeatedBigActiveMass Vb b) f := by
  have hμ (source : RepeatedBigLists Pb J ell) : 0 ≤ repeatedBigActiveMass Vb b source := by
    apply prod_nonneg
    intro g hg
    apply prod_nonneg
    intro s hs
    exact tiltedPhysicalBirthLaw_nonneg Vb g (b g) (hV g) (hb g) (source g s)
  exact clean_hybrid_pattern_projected_norm_le Vb b C ζ θ k p K d
    (repeatedBigActiveMass Vb b) hμ repeatedBigSymmetrizeLinear repeatedBigSymmetricSubspace
    (fun v => repeated_big_symmetrize_mem v)
    (fun v => repeated_big_symmetrize_norm_le _ hμ (repeated_big_active_mass_permutation Vb b) v)
    M hM hblock f
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rational_phase_fintype_interval_row_sum_le {Y : Type*} [Fintype Y]
    (t : Y → ℤ) (hinj : Function.Injective t) (A : ℤ) (V N : ℕ)
    (ht : ∀ y, A ≤ t y ∧ t y ≤ A + (V : ℤ))
    {u : ℤ} {r : ℕ} (hr : 0 < r) (hcop : (r : ℤ).gcd u = 1)
    {β : ℝ} (hβ : |β| ≤ 1 / (r : ℝ) ^ 2) (base : ℝ) :
    (∑ y, circleGeometricBound N (((u : ℝ) / r + β) * t y - base)) ≤
      (1 + 3 * (V : ℝ) / r) *
        (2 * (N : ℝ) + 2 * (r : ℝ) * (1 + Real.log r)) :=
  rational_phase_interval_row_sum_le_of_pos Finset.univ t hinj.injOn A V N
    (fun y _ => ht y) hr hcop hβ base
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem rational_phase_integer_interval_bilinear_norm_sq_le {Y : Type*} [Fintype Y]
    (t : Y → ℤ) (hinj : Function.Injective t) (A : ℤ) (V : ℕ)
    (ht : ∀ y, A ≤ t y ∧ t y ≤ A + (V : ℤ))
    {u : ℤ} {r : ℕ} (hr : 0 < r) (hcop : (r : ℤ).gcd u = 1)
    {β : ℝ} (hβ : |β| ≤ 1 / (r : ℝ) ^ 2)
    (a N : ℕ) (c : Fin N → ℂ) (b : Y → ℂ) :
    ‖∑ n : Fin N, ∑ y, c n * b y *
      (Complex.exp (Complex.I * (2 * Real.pi *
        (((u : ℝ) / r + β) * t y) : ℝ))) ^ (a + n.val)‖ ^ 2 ≤
      ((1 + 3 * (V : ℝ) / r) *
        (2 * (N : ℝ) + 2 * (r : ℝ) * (1 + Real.log r))) *
          (∑ n : Fin N, ‖c n‖ ^ 2) * ∑ y, ‖b y‖ ^ 2 := by
  apply circle_bilinear_norm_sq_le (fun y => ((u : ℝ) / r + β) * t y) a N c b
  intro y
  exact rational_phase_fintype_interval_row_sum_le t hinj A V N ht hr hcop hβ
    (((u : ℝ) / r + β) * t y)
end
section
open Finset Filter
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_coefficient_divisor_bound {c q : ℝ} {r : ℕ}
    (hc : 0 < c) (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ L : ℝ in atTop, ∀ jStar u : ℕ,
      0 ≤ candidateCoefficient c L q r jStar u ∧
      candidateCoefficient c L q r jStar u ≤ L^C *
        ((primePoolFreePart ((candidatePIndices c L).biUnion (candidatePBand (c * L))) u).divisors.card : ℝ) := by
  obtain ⟨C, hC, hW⟩ := exists_candidate_marked_weight_rpow_bound hc hq0 hq1
  refine ⟨C, hC, ?_⟩
  filter_upwards [hW, eventually_candidate_Q_weight_le_divisors hc hr] with L hw hq
  intro jStar u
  refine ⟨candidate_coefficient_nonneg c L hq0 r jStar u, ?_⟩
  unfold candidateCoefficient
  let n := primePoolFreePart ((candidatePIndices c L).biUnion (candidatePBand (c * L))) u
  have h := mul_le_mul (hq jStar n) (hw (u : ℤ)).2 (hw (u : ℤ)).1 (Nat.cast_nonneg _)
  simpa only [mul_comm] using h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_coefficient_le_exp_sqrt {c q : ℝ} {r : ℕ}
    (hc : 0 < c) (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1) :
    ∀ᶠ L : ℝ in atTop, ∀ jStar u : ℕ, (u : ℝ) ≤ 16 * Real.exp L →
      candidateCoefficient c L q r jStar u ≤ Real.exp ((2 * Real.log 2 + 1) * Real.sqrt L) := by
  filter_upwards [eventually_candidate_Q_weight_le_exp_sqrt hc hr,
    eventually_candidate_marked_multiplier_bound hc hq0 hq1 (2 * Real.log 2)] with L hq hW
  intro jStar u hu
  let n := primePoolFreePart ((candidatePIndices c L).biUnion (candidatePBand (c * L))) u
  have hn : (n : ℝ) ≤ 16 * Real.exp L := by
    have hnu : n ≤ u := Nat.div_le_self _ _
    exact (by exact_mod_cast hnu : (n : ℝ) ≤ (u : ℝ)).trans hu
  exact hW (u : ℤ) (candidateQWeight c L r jStar n)
    (candidate_Q_weight_nonneg c L r jStar n) (hq jStar n hn)
end
section
open Finset
open scoped Classical
section PhysicalPath
variable {G : Type*} [Fintype G] {P : G → Finset ℕ} {J ell n : ℕ}
  (C : Fin n → G → Finset (Fin J)) (aux : ∀ j, PhysicalAuxLabels P (C j))
  (k : Fin n → ℤ) (x : Fin (n + 1) → PhysicalState P J ell)
  (σ τ : Fin n → PhysicalPermutations G J ell)
  (hadm : ∀ j : Fin n, physicalAdmissible (C j) (aux j) (k j)
    (physicalPermutationEquiv (σ j) (x j.castSucc)) (physicalPermutationEquiv (τ j) (x j.succ)))
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h))) (g : G)
  (hk : ∀ j : Fin n, ∀ s, ¬ (((x j.castSucc).2.val g s).val : ℤ) ∣ k j)
  (β : ↥(P g) → ℝ) (η : Fin (n + 1) → ℝ) (V ρ : ℝ) (hV : V ≠ 0) (cap : ℕ)
variable [∀ p : ↥(P g), NeZero p.val]
end PhysicalPath
end
section
section Edge
variable {G : Type*} [Fintype G] {P : G → Finset ℕ} {J ell : ℕ}
  (C : G → Finset (Fin J)) (aux : PhysicalAuxLabels P C) (k : ℤ)
  (L R : PhysicalMarkLists P J ell) (a : ℤ) (σ τ : PhysicalPermutations G J ell)
  (hlist : physicalListAdmissible C aux (physicalPermuteLabels σ L) (physicalPermuteLabels τ R))
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
  (hcompat : ∀ g s t,
    ((physicalPermuteLabels σ L) g s).val = ((physicalPermuteLabels τ R) g t).val →
    (((physicalPermuteLabels σ L) g s).val : ℤ) ∣
      k * (physicalD C (physicalPermuteLabels σ L) aux : ℤ))
  (g : G) (hk : ∀ s, ¬ ((L g s).val : ℤ) ∣ k)
  (β : ↥(P g) → ℝ) (ρ V : ℝ) (cap : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalGroupPermutedBareRawEdge :
    GlobalBirthRawStep (R := fun p : ↥(P g) => ZMod p.val)
      (physicalGroupPhaseActivity L g) (physicalGroupPhaseActivity R g) :=
  globalBirthReindexStep
    (physical_group_phase_activity_permute σ L g)
    (physical_group_phase_activity_permute τ R g)
    (physicalGroupBareRawEdge C aux k (physicalPermuteLabels σ L)
      (physicalPermuteLabels τ R) a hlist hP hdis hcompat g
      (fun s => hk (σ g s)) β ρ V cap)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_permuted_bare_raw_edge_row
    (F : Finset ↥(P g) → FiniteOrderedTuple (Σ p : ↥(P g), ZMod p.val) → ℂ)
    (H : Finset ↥(P g)) (q : FiniteOrderedTuple (Σ p : ↥(P g), ZMod p.val)) :
    globalBirthRawStepRow
      (physicalGroupPermutedBareRawEdge C aux k L R a σ τ hlist hP hdis hcompat g hk β ρ V cap) F H q =
    globalBirthEdgeRawRow
      (physicalGroupUnsharedEmbedding C (physicalPermuteLabels σ L) g)
      (physicalGroupUnsharedEmbedding C (physicalPermuteLabels τ R) g)
      (physicalGroupPhaseDelta a (a + k * (physicalD C (physicalPermuteLabels σ L) aux : ℤ)) g)
      H q.2
      (globalBirthRawHitIndices
        (physicalGroupPhaseDelta a (a + k * (physicalD C (physicalPermuteLabels σ L) aux : ℤ)) g) q)
      β ρ V cap F := by
  exact global_birth_reindex_step_row _ _ _ F H q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_permuted_bare_raw_edge_kernel [∀ p : ↥(P g), NeZero p.val]
    (z w : (p : ↥(P g)) → GhostPhaseState (ZMod p.val)) :
    globalBirthRawStepKernel
      (physicalGroupPermutedBareRawEdge C aux k L R a σ τ hlist hP hdis hcompat g hk β ρ V cap) z w =
    globalBirthRawStepKernel
      (physicalGroupBareRawEdge C aux k (physicalPermuteLabels σ L)
        (physicalPermuteLabels τ R) a hlist hP hdis hcompat g
        (fun s => hk (σ g s)) β ρ V cap) z w := by
  exact global_birth_reindex_step_kernel _ _ _ z w
end Edge
end
section
open Finset Filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_subset_card_lower {c q : ℝ} {r : ℕ}
    (hc : 0 < c) (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (C : ℝ) {eps : ℝ} (heps : 0 < eps) :
    ∀ᶠ L : ℝ in atTop, ∀ (jStar : ℕ) (S : Finset ℕ),
      S ⊆ arithmeticProductWindow 1 (Real.exp L) →
      Real.exp L * L^(-C) ≤ (∑ u ∈ S, candidateCoefficient c L q r jStar u) →
      Real.exp ((1 - eps) * L) ≤ (S.card : ℝ) := by
  filter_upwards [eventually_candidate_coefficient_le_exp_sqrt hc hr hq0 hq1,
    eventually_weighted_mass_card_lower C (2 * Real.log 2 + 1) heps] with L hpoint hcard
  intro jStar S hS hmass
  apply hcard ℕ S (candidateCoefficient c L q r jStar) hmass
  intro u hu
  have hwindow := (mem_arithmeticProductWindow_iff one_ne_zero (Real.exp L)).mp (hS hu)
  exact hpoint jStar u (by simpa only [one_mul] using hwindow.2)
end
section
open Finset
open scoped Classical
section PhysicalPath
variable {G : Type*} [Fintype G] {P : G → Finset ℕ} {J ell n : ℕ}
  (C : Fin n → G → Finset (Fin J)) (aux : ∀ j, PhysicalAuxLabels P (C j))
  (k : Fin n → ℤ) (x : Fin (n + 1) → PhysicalState P J ell)
  (σ τ : Fin n → PhysicalPermutations G J ell)
  (hadm : ∀ j : Fin n, physicalAdmissible (C j) (aux j) (k j)
    (physicalPermutationEquiv (σ j) (x j.castSucc)) (physicalPermutationEquiv (τ j) (x j.succ)))
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h))) (g : G)
  (hk : ∀ j : Fin n, ∀ s, ¬ (((x j.castSucc).2.val g s).val : ℤ) ∣ k j)
  (β : ↥(P g) → ℝ) (η : Fin (n + 1) → ℝ) (V ρ : ℝ) (hV : V ≠ 0) (cap : ℕ)
variable [∀ p : ↥(P g), NeZero p.val]
end PhysicalPath
end
section
open Finset
open scoped Classical
section PhysicalPath
variable {G : Type*} [Fintype G] {P : G → Finset ℕ} {J ell n : ℕ}
  (C : Fin n → G → Finset (Fin J)) (aux : ∀ j, PhysicalAuxLabels P (C j))
  (k : Fin n → ℤ) (L : Fin (n + 1) → PhysicalMarkLists P J ell)
  (a : Fin (n + 1) → ℤ) (σ τ : Fin n → PhysicalPermutations G J ell)
  (hlist : ∀ j : Fin n, physicalListAdmissible (C j) (aux j)
    (physicalPermuteLabels (σ j) (L j.castSucc))
    (physicalPermuteLabels (τ j) (L j.succ)))
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
  (hcompat : ∀ j : Fin n, ∀ g s t,
    ((physicalPermuteLabels (σ j) (L j.castSucc)) g s).val =
      ((physicalPermuteLabels (τ j) (L j.succ)) g t).val →
    (((physicalPermuteLabels (σ j) (L j.castSucc)) g s).val : ℤ) ∣
      k j * (physicalD (C j) (physicalPermuteLabels (σ j) (L j.castSucc)) (aux j) : ℤ)) (g : G)
  (hk : ∀ j : Fin n, ∀ s, ¬ ((L j.castSucc g s).val : ℤ) ∣ k j)
  (β : ↥(P g) → ℝ) (η : Fin (n + 1) → ℝ) (V ρ : ℝ) (hV : V ≠ 0) (cap : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalGroupBareFiniteActivity (j : Fin (n + 1)) : ↥(P g) → Bool :=
  physicalGroupPhaseActivity (L j) g
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalGroupBareFiniteVisit (j : Fin (n + 1)) :
    GlobalBirthRawStep (R := fun p : ↥(P g) => ZMod p.val)
      (physicalGroupBareFiniteActivity L g j) (physicalGroupBareFiniteActivity L g j) :=
  physicalGroupRawVisit (L j) g β (η j) V ρ hV cap
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalGroupBareFiniteEdge (j : Fin n) :
    GlobalBirthRawStep (R := fun p : ↥(P g) => ZMod p.val)
      (physicalGroupBareFiniteActivity L g j.castSucc) (physicalGroupBareFiniteActivity L g j.succ) :=
  physicalGroupPermutedBareRawEdge (C j) (aux j) (k j)
    (L j.castSucc) (L j.succ) (a j.castSucc) (σ j) (τ j)
    (hlist j) hP hdis (hcompat j) g (hk j) β ρ V cap
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalGroupBareAtomicActivity (i : ℕ) : ↥(P g) → Bool :=
  globalBirthFiniteActivity (physicalGroupBareFiniteActivity L g) (i / 2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalGroupBareFiniteStep (i : ℕ) :
    GlobalBirthRawStep (R := fun p : ↥(P g) => ZMod p.val)
      (physicalGroupBareAtomicActivity L g i) (physicalGroupBareAtomicActivity L g (i + 1)) :=
  globalBirthFiniteAlternatingStep (physicalGroupBareFiniteActivity L g)
    (physicalGroupBareFiniteVisit L g β η V ρ hV cap)
    (physicalGroupBareFiniteEdge C aux k L a σ τ hlist hP hdis hcompat g hk β V ρ cap) i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [Fintype G] in
theorem physical_group_bare_atomic_activity_initial :
    physicalGroupBareAtomicActivity L g 0 = physicalGroupPhaseActivity (L 0) g := by
  simpa only [physicalGroupBareAtomicActivity, Nat.zero_div, physicalGroupBareFiniteActivity, Fin.val_zero] using
    (global_birth_finite_activity_at (physicalGroupBareFiniteActivity L g) (0 : Fin (n + 1)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [Fintype G] in
theorem physical_group_bare_atomic_activity_terminal :
    physicalGroupBareAtomicActivity L g (2 * n + 1) =
      physicalGroupPhaseActivity (L (Fin.last n)) g := by
  unfold physicalGroupBareAtomicActivity
  rw [show (2 * n + 1) / 2 = n by omega]
  exact global_birth_finite_activity_tail (physicalGroupBareFiniteActivity L g) n le_rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_bare_finite_visit_row (j : Fin (n + 1))
    (F : Finset ↥(P g) → FiniteOrderedTuple (Σ p : ↥(P g), ZMod p.val) → ℂ)
    (H : Finset ↥(P g)) (q : FiniteOrderedTuple (Σ p : ↥(P g), ZMod p.val)) :
    globalBirthRawStepRow
      (physicalGroupBareFiniteStep C aux k L a σ τ hlist hP hdis hcompat g hk β η V ρ hV cap (2 * j.val)) F H q =
      globalBirthGhostVisitRawRow (fun _ => 0) β (η j) V ρ cap H q.2 F := by
  exact global_birth_finite_alternating_row_even (physicalGroupBareFiniteActivity L g)
    (physicalGroupBareFiniteVisit L g β η V ρ hV cap)
    (physicalGroupBareFiniteEdge C aux k L a σ τ hlist hP hdis hcompat g hk β V ρ cap) j F H q
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_group_bare_finite_edge_row (j : Fin n)
    (F : Finset ↥(P g) → FiniteOrderedTuple (Σ p : ↥(P g), ZMod p.val) → ℂ)
    (H : Finset ↥(P g)) (q : FiniteOrderedTuple (Σ p : ↥(P g), ZMod p.val)) :
    globalBirthRawStepRow
      (physicalGroupBareFiniteStep C aux k L a σ τ hlist hP hdis hcompat g hk β η V ρ hV cap (2 * j.val + 1)) F H q =
      globalBirthRawStepRow
        (physicalGroupPermutedBareRawEdge (C j) (aux j) (k j)
          (L j.castSucc) (L j.succ) (a j.castSucc) (σ j) (τ j)
          (hlist j) hP hdis (hcompat j) g (hk j) β ρ V cap) F H q :=
  global_birth_finite_alternating_row_odd (physicalGroupBareFiniteActivity L g)
    (physicalGroupBareFiniteVisit L g β η V ρ hV cap)
    (physicalGroupBareFiniteEdge C aux k L a σ τ hlist hP hdis hcompat g hk β V ρ cap) j F H q
variable [∀ p : ↥(P g), NeZero p.val]
end PhysicalPath
end
section
open Finset Filter
open scoped Topology
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_marked_primes_permute {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (σ : PhysicalPermutations G J ell)
    (L : PhysicalMarkLists P J ell) :
    physicalMarkedPrimes (physicalPermuteLabels σ L) = physicalMarkedPrimes L := by
  ext p
  simp only [mem_physical_marked_primes, physical_group_marks_permute]
section ResiduePath
variable {G : Type*} [Fintype G] {P : G → Finset ℕ} {J ell n : ℕ}
  (C : Fin n → G → Finset (Fin J)) (aux : ∀ j, PhysicalAuxLabels P (C j))
  (k : Fin n → ℤ) (L : Fin (n + 1) → PhysicalMarkLists P J ell)
  (a : Fin (n + 1) → ℤ) (σ τ : Fin n → PhysicalPermutations G J ell)
  (hstep : ∀ j : Fin n, a j.succ = a j.castSucc +
    k j * (physicalD (C j) (physicalPermuteLabels (σ j) (L j.castSucc)) (aux j) : ℤ))
  (ζ : ∀ p : PhysicalPrime P, ZMod p.2.val)
  (hmarks : ∀ j : Fin (n + 1), ∀ p ∈ physicalMarkedPrimes (L j),
    ζ p = -(a j : ZMod p.2.val))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hstep hmarks in
theorem physical_group_residue_path_compatibility (j : Fin n) :
    ∀ g s t,
    ((physicalPermuteLabels (σ j) (L j.castSucc)) g s).val =
      ((physicalPermuteLabels (τ j) (L j.succ)) g t).val →
    (((physicalPermuteLabels (σ j) (L j.castSucc)) g s).val : ℤ) ∣
      k j * (physicalD (C j) (physicalPermuteLabels (σ j) (L j.castSucc)) (aux j) : ℤ) := by
  apply physical_bare_step_compatibility_of_residues (C j) (aux j) (k j)
    (physicalPermuteLabels (σ j) (L j.castSucc))
    (physicalPermuteLabels (τ j) (L j.succ)) ζ (a j.castSucc)
  · simpa only [physical_marked_primes_permute] using hmarks j.castSucc
  · simpa only [physical_marked_primes_permute, ← hstep j] using hmarks j.succ
variable
  (hlist : ∀ j : Fin n, physicalListAdmissible (C j) (aux j)
    (physicalPermuteLabels (σ j) (L j.castSucc))
    (physicalPermuteLabels (τ j) (L j.succ)))
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h))) (g : G)
  (hk : ∀ j : Fin n, ∀ s, ¬ ((L j.castSucc g s).val : ℤ) ∣ k j)
  (β : ↥(P g) → ℝ) (η : Fin (n + 1) → ℝ) (V ρ : ℝ) (hV : V ≠ 0) (cap : ℕ)
variable [∀ p : ↥(P g), NeZero p.val]
end ResiduePath
end
section
open Finset
open scoped Classical
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  {P : G → Finset ℕ}
  {J ell : ℕ}
  (b : ∀ g, P g → ℝ)
  (hb : ∀ g p, 0 < b g p)
include G sharedInstance1 P J ell b hb
end
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  {P : G → Finset ℕ}
  {J ell : ℕ}
  (V : G → ℝ)
  (b : ∀ g, P g → ℝ)
include G sharedInstance1 P J ell V b
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem repeated_big_active_mass_density
    (L : RepeatedBigLists P J ell) :
    repeatedBigActiveMass V b L =
      repeatedBigActiveMass V (fun _ _ => 1) L * cleanActiveDensity b L := by
  unfold repeatedBigActiveMass cleanActiveDensity
  rw [← prod_mul_distrib]
  apply prod_congr rfl
  intro g _
  simpa only [tiltedPhysicalBirthLaw, div_one] using
    physical_tilted_birth_product_eq V (fun _ : PhysicalSlots J ell => g) b (L g)
end
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def cleanActiveEmbedding {X : Type*} [Fintype X] (w : X → ℝ) :
    (X → ℂ) →ₗ[ℂ] EuclideanSpace ℂ X where
  toFun f := WithLp.toLp 2 (fun x => (Real.sqrt (w x) : ℂ) * f x)
  map_add' f g := by ext x; exact mul_add _ _ _
  map_smul' c f := by ext x; change _ * (c * _) = c * (_ * _); ring
section
variable
  {X : Type*}
  [sharedInstance1 : Fintype X]
  (w : X → ℝ)
  (hw : ∀ x, 0 ≤ w x)
include X sharedInstance1 w hw
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_active_embedding_norm  (f : X → ℂ) :
    ‖cleanActiveEmbedding w f‖ = cleanActiveNorm w f := by
  rw [EuclideanSpace.norm_eq]
  congr 1
  apply sum_congr rfl
  intro x _
  change ‖(Real.sqrt (w x) : ℂ) * f x‖ ^ 2 = w x * ‖f x‖ ^ 2
  rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (hw x)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_active_norm_add_le  (f g : X → ℂ) :
    cleanActiveNorm w (f + g) ≤ cleanActiveNorm w f + cleanActiveNorm w g := by
  simp only [← clean_active_embedding_norm w hw, map_add]
  exact norm_add_le _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_active_norm_sub_le  (f g : X → ℂ) :
    cleanActiveNorm w (f - g) ≤ cleanActiveNorm w f + cleanActiveNorm w g := by
  simp only [← clean_active_embedding_norm w hw, map_sub]
  exact norm_sub_le _ _
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_active_norm_sum_le {X I : Type*} [Fintype X] (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (s : Finset I) (f : I → X → ℂ) :
    cleanActiveNorm w (∑ i ∈ s, f i) ≤ ∑ i ∈ s, cleanActiveNorm w (f i) := by
  simp only [← clean_active_embedding_norm w hw, map_sum]
  exact norm_sum_le _ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_active_norm_smul {X : Type*} [Fintype X] (w : X → ℝ)
    (hw : ∀ x, 0 ≤ w x) (c : ℂ) (f : X → ℂ) :
    cleanActiveNorm w (c • f) = ‖c‖ * cleanActiveNorm w f := by
  simp only [← clean_active_embedding_norm w hw, map_smul, norm_smul]
end
section
open Finset Filter
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primeProductWindow_subset_primeBand {P : Finset ℕ} {R X : ℝ}
    (hP : ∀ p ∈ P, p.Prime) (hR : 0 < R) (hX : 0 < X) :
    primeProductWindow P R X ⊆ primeBand (X / R) (16 * (X / R)) := by
  intro p hp
  obtain ⟨hpP, hlo, hhi⟩ := mem_filter.mp hp
  apply (mem_primeBand_iff (by positivity) (by positivity) p).mpr
  refine ⟨hP p hpP, (div_lt_iff₀ hR).mpr hlo, ?_⟩
  simpa only [mul_div_assoc] using (le_div_iff₀ hR).mpr hhi
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem primeProductWindow_card_upper_from_harmonic {P : Finset ℕ} {R X H : ℝ}
    (hP : ∀ p ∈ P, p.Prime) (hR : 0 < R) (hX : 0 < X)
    (hH : primeBandHarmonic (X / R) (16 * (X / R)) ≤ H) :
    ((primeProductWindow P R X).card : ℝ) ≤ 16 * (X / R) * H := by
  have hA : 0 < X / R := div_pos hX hR
  have hB : 0 < 16 * (X / R) := by positivity
  calc
    ((primeProductWindow P R X).card : ℝ) ≤
        ((primeBand (X / R) (16 * (X / R))).card : ℝ) := by
      exact_mod_cast card_le_card (primeProductWindow_subset_primeBand hP hR hX)
    _ ≤ H * (16 * (X / R)) :=
      (div_le_iff₀ hB).mp ((primeBandHarmonic_card_bounds hA (by linarith)).1.trans hH)
    _ = 16 * (X / R) * H := by ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_free_prime_log_bounds_of_nonempty {c L R : ℝ} (hR : 0 < R)
    (hne : (primeProductWindow (candidateQBand (c * L) 0) R (Real.exp L)).Nonempty) :
    c * L - Real.log 16 ≤ Real.log (Real.exp L / R) ∧
      Real.log (Real.exp L / R) ≤ (6 / 5 : ℝ) * c * L := by
  obtain ⟨q, hq⟩ := hne
  obtain ⟨hqP, hqlo, hqhi⟩ := mem_filter.mp hq
  have hband : q.Prime ∧ Real.exp (c * L) < (q : ℝ) ∧
      (q : ℝ) ≤ Real.exp ((6 / 5 : ℝ) * c * L) := by
    simpa only [candidateQBand, mem_dyadicPrimeBand_iff, pow_zero, div_one, one_mul,
      mul_assoc] using hqP
  have hY : 0 < Real.exp L / R := div_pos (Real.exp_pos L) hR
  have hYq : Real.exp L / R < (q : ℝ) := (div_lt_iff₀ hR).mpr hqlo
  have hqY : (q : ℝ) ≤ 16 * (Real.exp L / R) := by
    simpa only [mul_div_assoc] using (le_div_iff₀ hR).mpr hqhi
  constructor
  · have hlog := Real.log_le_log (Real.exp_pos (c * L)) (hband.2.1.le.trans hqY)
    rw [Real.log_exp, Real.log_mul (by norm_num : (16 : ℝ) ≠ 0) hY.ne'] at hlog
    linarith
  · simpa only [Real.log_exp] using Real.log_le_log hY (hYq.le.trans hband.2.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_free_prime_card_upper {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ R : ℝ, 0 < R →
      ((primeProductWindow (candidateQBand (c * L) 0) R (Real.exp L)).card : ℝ) ≤
        (512 * (Real.log 4 + 1) / c) * Real.exp L / (R * L) := by
  have ha : 0 < c / 2 := by positivity
  have hab : c / 2 ≤ (6 / 5 : ℝ) * c := by linarith
  filter_upwards [eventually_uniform_wide_prime_log_window ha hab,
    eventually_gt_atTop (0 : ℝ), eventually_ge_atTop ((2 * Real.log 16) / c)] with L hwide hL hlarge
  intro R hR
  by_cases hne : (primeProductWindow (candidateQBand (c * L) 0) R (Real.exp L)).Nonempty
  · obtain ⟨hlo, hhi⟩ := candidate_free_prime_log_bounds_of_nonempty hR hne
    have hthreshold : 2 * Real.log 16 ≤ L * c := (div_le_iff₀ hc).mp hlarge
    have hlo' : (c / 2) * L ≤ Real.log (Real.exp L / R) := by nlinarith
    have hH := (hwide (Real.log (Real.exp L / R)) hlo' hhi).2
    have hH' : primeBandHarmonic (Real.exp L / R) (16 * (Real.exp L / R)) ≤
        ((16 * (Real.log 4 + 1)) / (c / 2)) / L := by
      simpa only [Real.exp_add, Real.exp_log (div_pos (Real.exp_pos L) hR),
        Real.exp_log (by norm_num : (0 : ℝ) < 16), mul_comm (Real.exp L / R) 16] using hH
    have hb := primeProductWindow_card_upper_from_harmonic
      (P := candidateQBand (c * L) 0)
      (fun p hp => (mem_filter.mp hp).2) hR (Real.exp_pos L) hH'
    convert hb using 1
    ring
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty, Nat.cast_zero]
    positivity
end
section
open Finset Filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateQRestChoices (c L : ℝ) (r jStar : ℕ) (hr : 0 < r)
    (slot : {slot : (candidateQIndices c L) × Fin r // slot ≠ candidateFreeSlot c L r hr}) : Finset ℕ :=
  candidateQSlotChoices c L r jStar slot.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateQRestHarmonicMass (c L : ℝ) (r jStar : ℕ) (hr : 0 < r) : ℝ :=
  ∑' n : ℕ,
    orderedSlotWeight (candidateQRestChoices c L r jStar hr)
      ((r.factorial : ℝ)^(candidateQIndices c L).card) n / (n : ℝ)
section
variable
  (c L : ℝ)
  (r jStar : ℕ)
  (hr : 0 < r)
include c L r jStar hr
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_Q_free_choice  (hj : 0 < jStar) :
    candidateQSlotChoices c L r jStar (candidateFreeSlot c L r hr) = candidateQBand (c * L) 0 := by
  have hnot : (0 : ℕ) ≠ jStar := Nat.ne_of_lt hj
  simp only [candidateQSlotChoices, candidateFreeSlot, hnot, false_and, if_false]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_Q_harmonic_mass_free_factor  (hj : 0 < jStar) :
    candidateQHarmonicMass c L r jStar =
      (∑ p ∈ candidateQBand (c * L) 0, 1 / (p : ℝ)) *
        candidateQRestHarmonicMass c L r jStar hr := by
  have h := ordered_slot_harmonic_split (candidateQSlotChoices c L r jStar)
    (candidateFreeSlot c L r hr) ((r.factorial : ℝ)^(candidateQIndices c L).card)
  rw [candidate_Q_free_choice c L r jStar hr hj] at h
  exact h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_Q_rest_harmonic_nonneg  :
    0 ≤ candidateQRestHarmonicMass c L r jStar hr := by
  apply tsum_nonneg
  intro n
  exact div_nonneg (ordered_slot_weight_nonneg _ (by positivity) n) (Nat.cast_nonneg n)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_Q_rest_harmonic_eq_tuple_sum  :
    candidateQRestHarmonicMass c L r jStar hr =
      ∑ x : ∀ slot, candidateQRestChoices c L r jStar hr slot,
        (1 / (orderedSlotProduct (candidateQRestChoices c L r jStar hr) x : ℝ)) /
          ((r.factorial : ℝ)^(candidateQIndices c L).card) :=
  ordered_slot_harmonic_eq_tuple_sum _ _
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_Q_rest_harmonic_upper {c : ℝ} (hc : 0 < c)
    (r : ℕ) (hr : 0 < r) :
    ∃ V : ℝ, 0 < V ∧ ∀ᶠ L : ℝ in atTop, ∀ jStar : ℕ, 0 < jStar →
      candidateQRestHarmonicMass c L r jStar hr ≤ V * candidateQHarmonicMass c L r jStar := by
  obtain ⟨v, V, hv, hV, hband⟩ := exists_candidateQBands_bounds hc
  refine ⟨1 / v, by positivity, ?_⟩
  filter_upwards [hband] with L hb
  intro jStar hj
  have hzero : 0 ∈ candidateQIndices c L := by simp [candidateQIndices]
  have hlower := (hb.2.2 0 hzero).2.2.1
  have h := mul_le_mul_of_nonneg_right hlower
    (candidate_Q_rest_harmonic_nonneg c L r jStar hr)
  rw [← candidate_Q_harmonic_mass_free_factor c L r jStar hr hj] at h
  calc
    _ ≤ candidateQHarmonicMass c L r jStar / v :=
      (le_div_iff₀ hv).mpr (by simpa only [mul_comm v] using h)
    _ = _ := by ring
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem supported_free_window_convolution_eq (P S : Finset ℕ)
    (a b W : ℕ → ℝ) (X : ℝ)
    (hS : ∀ p ∈ S, p ∈ Nat.factoredNumbers P)
    (hb : ∀ n, b n ≠ 0 → n ≠ 0 ∧ Disjoint n.primeFactors P)
    (hprod : ∀ p ∈ S, ∀ n, b n ≠ 0 → W (p * n) = a p * b n)
    (hcovered : ∀ u ∈ arithmeticProductWindow 1 X, W u ≠ 0 →
      ∃ p ∈ S, ∃ n ∈ arithmeticProductWindow p X, b n ≠ 0 ∧ p * n = u) :
    (∑ p ∈ S, a p * ∑ n ∈ arithmeticProductWindow p X, b n) =
      ∑ u ∈ arithmeticProductWindow 1 X, W u := by
  classical
  let T : Finset (Σ _p : ℕ, ℕ) :=
    S.sigma (fun p => (arithmeticProductWindow p X).filter (fun n => b n ≠ 0))
  let f : (Σ _p : ℕ, ℕ) → ℕ := fun z => z.1 * z.2
  have hinj : Set.InjOn f T := by
    intro x hx y hy hxy
    have hx' := mem_sigma.mp hx
    have hy' := mem_sigma.mp hy
    have hbx := hb x.2 (mem_filter.mp hx'.2).2
    have hby := hb y.2 (mem_filter.mp hy'.2).2
    obtain ⟨hp, hn⟩ := supported_free_product_unique
      (hS x.1 hx'.1) hbx.1 hbx.2 (hS y.1 hy'.1) hby.1 hby.2 hxy
    exact Sigma.ext hp (heq_of_eq hn)
  have hsubset : T.image f ⊆ arithmeticProductWindow 1 X := by
    intro u hu
    obtain ⟨z, hz, rfl⟩ := mem_image.mp hu
    have hz' := mem_sigma.mp hz
    have hwindow := (mem_filter.mp hz'.2).1
    have hp0 := Nat.ne_zero_of_mem_factoredNumbers (hS z.1 hz'.1)
    have hrange := (mem_arithmeticProductWindow_iff hp0 X).mp hwindow
    apply (mem_arithmeticProductWindow_iff one_ne_zero X).mpr
    simpa only [one_mul, f] using hrange
  calc
    _ = ∑ z ∈ T, W (f z) := by
      dsimp only [T, f]
      rw [sum_sigma]
      apply sum_congr rfl
      intro p hp
      rw [← sum_filter_ne_zero (arithmeticProductWindow p X), mul_sum]
      apply sum_congr rfl
      intro n hn
      exact (hprod p hp n (mem_filter.mp hn).2).symm
    _ = ∑ u ∈ T.image f, W u := (sum_image hinj).symm
    _ = _ := by
      apply sum_subset hsubset
      intro u hu hnot
      by_contra hWu
      obtain ⟨p, hp, n, hn, hbn, hpn⟩ := hcovered u hu hWu
      apply hnot
      exact mem_image.mpr ⟨⟨p, n⟩, mem_sigma.mpr ⟨hp, mem_filter.mpr ⟨hn, hbn⟩⟩, hpn⟩
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem indexed_free_prime_mass_upper {T : Type*} [Fintype T]
    (S P : Finset ℕ) (W : ℕ → ℝ) (R : T → ℕ) (N X H : ℝ)
    (hN : 0 ≤ N) (hW : ∀ n ∈ S, 0 ≤ W n)
    (hcount : ∀ n ∈ S, ∀ t : T,
      ((primeProductWindow P ((n * R t : ℕ) : ℝ) X).card : ℝ) ≤
        (X / ((n * R t : ℕ) : ℝ)) * H) :
    (∑ n ∈ S, ∑ t : T,
      (W n / N) * ((primeProductWindow P ((n * R t : ℕ) : ℝ) X).card : ℝ)) ≤
      X * H * (∑ n ∈ S, W n / (n : ℝ)) *
        (∑ t : T, (1 / (R t : ℝ)) / N) := by
  classical
  calc
    _ ≤ ∑ n ∈ S, ∑ t : T,
        (W n / N) * ((X / ((n * R t : ℕ) : ℝ)) * H) := by
      apply sum_le_sum
      intro n hn
      apply sum_le_sum
      intro t _
      exact mul_le_mul_of_nonneg_left (hcount n hn t) (div_nonneg (hW n hn) hN)
    _ = _ := by
      symm
      simp only [mul_sum, sum_mul]
      rw [sum_comm]
      apply sum_congr rfl
      intro n _
      apply sum_congr rfl
      intro t _
      simp only [Nat.cast_mul, div_eq_mul_inv, mul_inv]
      ring
end
section
open Finset Filter
open scoped Topology
end
section
open Finset
open scoped Classical
section Events
variable {P : Type*} [Fintype P] [DecidableEq P] {R : P → Type*}
  [∀ p, AddGroup (R p)] [∀ p, DecidableEq (R p)] {a b : P → Bool}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def GlobalBirthRawEvent (step : GlobalBirthRawStep (R := R) a b)
    (s : GlobalBirthHistoryState R) : Type _ :=
  match step with
  | .visit h _ _ _ _ _ _ =>
      Σ _T : ↥((globalBirthVisitZeroIndices h s.2.2).powerset),
        Σ m : ↥(range (((univ : Finset P) \ s.1).card + 1)),
          Fin m.val ↪ ↥((univ : Finset P) \ s.1)
  | .edge (t := t) delta _ _ _ _ _ _ _ _ _ =>
      Finset (Fin t) × FixedTargetEdgeEvent (Fin t) (Fin s.2.1) P
        (globalBirthRawHitIndices delta s.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable abbrev globalBirthRawEventFintype
    (step : GlobalBirthRawStep (R := R) a b) (s : GlobalBirthHistoryState R) :
    Fintype (GlobalBirthRawEvent step s) := by
  cases step <;> unfold GlobalBirthRawEvent <;> infer_instance
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def globalBirthRawEventTarget (step : GlobalBirthRawStep (R := R) a b)
    (s : GlobalBirthHistoryState R) : GlobalBirthRawEvent step s → GlobalBirthHistoryState R :=
  match step with
  | .visit h _ _ _ _ _ _ => fun e =>
      (s.1 ∪ globalVisitBirthRange (univ \ s.1) e.2.2,
        retainedBirthTuple s.2.2 (univ \ e.1.val)
          (fun j => ⟨(e.2.2 j).val, h (e.2.2 j).val⟩))
  | .edge delta _ source _ _ _ _ _ _ _ => fun e =>
      (s.1 ∪ univ.image (unrestrictedEdgeTarget s.2.2 Sigma.fst e.2.1 e.2.2.1 e.2.2.2),
        unrestrictedEdgeOutput source s.2.2 (fun p => ⟨p, 0⟩)
          (unrestrictedPhaseTransport delta) e.1 e.2.1 e.2.2.1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def globalBirthRawEventWeight (step : GlobalBirthRawStep (R := R) a b)
    (s : GlobalBirthHistoryState R) : GlobalBirthRawEvent step s → ℝ :=
  match step with
  | .visit h β η V ρ _ _ => fun e =>
      (((-η / ρ) ^ e.1.val.card *
        ((1 - η) / ρ ^ 2) ^ (globalBirthVisitZeroIndices h s.2.2 \ e.1.val).card) *
        ((-η * V / ρ) ^ e.2.1.val * (∏ j, β (e.2.2 j).val / V))) /
          (e.2.1.val.factorial : ℝ)
  | .edge delta _ source _ _ _ β ρ V _ => fun e =>
      unrestrictedEdgeEventMass source s.2.2 (fun p => ⟨p, 0⟩)
        (unrestrictedPhaseTransport delta) (fun z => z.2 = 0) (fun p => β p / V)
        ρ V e.1 e.2.1 e.2.2.1 e.2.2.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def globalBirthRawEventAllowed (step : GlobalBirthRawStep (R := R) a b)
    (s : GlobalBirthHistoryState R) : GlobalBirthRawEvent step s → Prop :=
  match step with
  | .visit h _ _ _ _ _ cap => fun e =>
      (retainedBirthTuple s.2.2 (univ \ e.1.val)
        (fun j => ⟨(e.2.2 j).val, h (e.2.2 j).val⟩)).1 ≤ cap
  | .edge delta _ source target _ _ _ _ _ cap => fun e =>
      (unrestrictedEdgeTarget s.2.2 Sigma.fst e.2.1 e.2.2.1 e.2.2.2 = target ∧
        ∀ j, e.2.2.2 j ∉ s.1) ∧
      (unrestrictedEdgeOutput source s.2.2 (fun p => ⟨p, 0⟩)
        (unrestrictedPhaseTransport delta) e.1 e.2.1 e.2.2.1).1 ≤ cap
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def globalBirthRawEventMass (step : GlobalBirthRawStep (R := R) a b)
    (s : GlobalBirthHistoryState R) (e : GlobalBirthRawEvent step s) : ℝ :=
  if globalBirthRawEventAllowed step s e then globalBirthRawEventWeight step s e else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_raw_step_event_sum (step : GlobalBirthRawStep (R := R) a b)
    (s : GlobalBirthHistoryState R) (F : GlobalBirthHistoryState R → ℂ) :
    let _ := globalBirthRawEventFintype step s
    globalBirthRawStepRow step (fun H q => F (H, q)) s.1 s.2 =
      ∑ e : GlobalBirthRawEvent step s,
        (globalBirthRawEventMass step s e : ℂ) * F (globalBirthRawEventTarget step s e) := by
  cases step with
  | visit h β η V ρ hV cap =>
      simp only [GlobalBirthRawEvent, Fintype.sum_sigma,
        globalBirthRawStepRow, globalBirthGhostVisitRawRow, globalBirthRawEventMass,
        globalBirthRawEventAllowed, globalBirthRawEventWeight, globalBirthRawEventTarget]
      rw [← sum_coe_sort (globalBirthVisitZeroIndices h s.2.2).powerset]
      apply sum_congr rfl
      intro T hT
      rw [← sum_coe_sort (range (((univ : Finset P) \ s.1).card + 1))]
      apply sum_congr rfl
      intro m hm
      apply sum_congr rfl
      intro f _
      split_ifs <;> simp
  | edge delta hshared source target hsource htarget β ρ V cap =>
      simp only [GlobalBirthRawEvent, Fintype.sum_prod_type,
        Fintype.sum_sigma, globalBirthRawStepRow, globalBirthEdgeRawRow, unrestrictedEdgeAction,
        globalBirthRawEventMass, globalBirthRawEventAllowed,
        globalBirthRawEventWeight, globalBirthRawEventTarget]
      apply sum_congr rfl
      intro stores _
      apply sum_congr rfl
      intro promotions _
      apply sum_congr rfl
      intro e _
      apply sum_congr rfl
      intro fresh _
      split_ifs <;> simp_all
      all_goals
        first
        | apply Or.inl; intro hcap; omega
        | aesop
end Events
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_operator_list_action_append {K X : Type*}
    (row : K → (X → ℂ) → X → ℂ) (ks ls : List K) (F : X → ℂ) :
    finiteOperatorListAction row (ks ++ ls) F =
      finiteOperatorListAction row ks (finiteOperatorListAction row ls F) := by
  induction ks with
  | nil => rfl
  | cons k ks ih => simp only [List.cons_append, finiteOperatorListAction, ih]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_row_composition_eq_operator_list {X : Type*}
    (row : ℕ → (X → ℂ) → X → ℂ) (n : ℕ) (F : X → ℂ) :
    finiteRowComposition (S := fun _ => X) row n F =
      finiteOperatorListAction row (List.range n) F := by
  induction n generalizing F with
  | zero => rfl
  | succ n ih =>
      rw [finite_row_composition_succ, List.range_succ, finite_operator_list_action_append]
      exact ih (row n F)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def finiteEventPathAllowed {K X : Type*} (E : K → X → Type*)
    (target : ∀ k x, E k x → X) (allowed : ∀ k x, E k x → Prop) :
    ∀ ks x, FiniteEventPath E target ks x → Prop
  | [], _, _ => True
  | k :: ks, x, ⟨e, p⟩ => allowed k x e ∧ finiteEventPathAllowed E target allowed ks _ p
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteAlternatingPairing {X : Type*} [Fintype X]
    (G E : ℕ → X → X → ℝ) (f q : X → ℝ) (n : ℕ) : ℝ :=
  ∑ x, q x * finitePathAction (finiteAlternatingKernel G E) f (2 * n + 1) x
section Kernels
variable {I : Type*} [Fintype I] {R : I → Type*}
  [∀ p, Fintype (R p)] [∀ p, DecidableEq (R p)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostPhaseTensorDiagonal (h : (p : I) → R p) (ρ : I → ℝ)
    (z : (p : I) → GhostPhaseState (R p)) : ℝ :=
  ∏ p, ghostPhaseDiagonal (h p) (ρ p) (z p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostPhaseCappedVisit (a : I → Bool) (h : (p : I) → R p)
    (η β : I → ℝ) (cap : ℕ) (z w : (p : I) → GhostPhaseState (R p)) : ℝ :=
  if (ghostPhasePendingSupport z).card ≤ cap then
    ∏ p, ghostPhaseVisit (a p) (h p) (η p) (β p) (z p) (w p) else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostPhaseCappedDampedVisit (a : I → Bool) (h : (p : I) → R p)
    (η β ρ : I → ℝ) (cap : ℕ) (z w : (p : I) → GhostPhaseState (R p)) : ℝ :=
  if (ghostPhasePendingSupport z).card ≤ cap then
    ∏ p, ghostPhaseDampedVisit (a p) (h p) (η p) (β p) (ρ p) (z p) (w p) else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostPhaseCappedEdge (atgt asrc : I → Bool)
    (htgt hsrc : (p : I) → R p) (β V : I → ℝ) (cap : ℕ)
    (z w : (p : I) → GhostPhaseState (R p)) : ℝ :=
  if (ghostPhasePendingSupport z).card ≤ cap then
    ∏ p, (if atgt p && !(asrc p) then (V p)⁻¹ else 1) *
      ghostPhaseEdge (atgt p) (asrc p) (htgt p) (hsrc p) (β p) (z p) (w p) else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostPhaseCappedDampedEdge (atgt asrc : I → Bool)
    (htgt hsrc : (p : I) → R p) (β V ρtgt ρsrc : I → ℝ) (cap : ℕ)
    (z w : (p : I) → GhostPhaseState (R p)) : ℝ :=
  if (ghostPhasePendingSupport z).card ≤ cap then
    ∏ p, (if atgt p && !(asrc p) then (V p)⁻¹ else 1) *
      ghostPhaseDampedEdge (atgt p) (asrc p) (htgt p) (hsrc p) (β p)
        (ρtgt p) (ρsrc p) (z p) (w p) else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [∀ p, Fintype (R p)] in
theorem ghost_phase_tensor_diagonal_ne_zero (h : (p : I) → R p) (ρ : I → ℝ)
    (hρ : ∀ p, ρ p ≠ 0) (z : (p : I) → GhostPhaseState (R p)) :
    ghostPhaseTensorDiagonal h ρ z ≠ 0 :=
  prod_ne_zero_iff.mpr (fun p _ => ghostPhaseDiagonal_ne_zero (h p) (hρ p) (z p))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [∀ p, Fintype (R p)] in
theorem ghost_phase_capped_visit_diagonal (a : I → Bool) (h : (p : I) → R p)
    (η β ρ : I → ℝ) (cap : ℕ) (z w : (p : I) → GhostPhaseState (R p)) :
    ghostPhaseCappedDampedVisit a h η β ρ cap z w =
      ghostPhaseCappedVisit a h η β cap z w /
        (ghostPhaseTensorDiagonal h ρ z * ghostPhaseTensorDiagonal h ρ w) := by
  unfold ghostPhaseCappedDampedVisit ghostPhaseCappedVisit
  split_ifs
  · simp only [ghostPhaseDampedVisit, prod_div_distrib, prod_mul_distrib,
      ghostPhaseTensorDiagonal]
  · exact (zero_div _).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_capped_edge_diagonal (atgt asrc : I → Bool)
    (htgt hsrc : (p : I) → R p) (β V ρtgt ρsrc : I → ℝ) (cap : ℕ)
    (z w : (p : I) → GhostPhaseState (R p)) :
    ghostPhaseCappedDampedEdge atgt asrc htgt hsrc β V ρtgt ρsrc cap z w =
      ghostPhaseTensorDiagonal htgt ρtgt z *
        ghostPhaseCappedEdge atgt asrc htgt hsrc β V cap z w *
          ghostPhaseTensorDiagonal hsrc ρsrc w := by
  unfold ghostPhaseCappedDampedEdge ghostPhaseCappedEdge
  split_ifs
  · simp only [ghostPhaseDampedEdge, prod_mul_distrib, ghostPhaseTensorDiagonal]
    ring
  · ring
end Kernels
section History
variable {I : Type*} [Fintype I] [DecidableEq I] {R : I → Type*}
  [∀ p, Fintype (R p)] [∀ p, DecidableEq (R p)]
  (a : I → ℕ → Bool) (h : (p : I) → ℕ → R p) (η : I → ℕ → ℝ)
  (β V : I → ℝ) (ρ : I → ℕ → ℝ) (visitCap edgeCap : ℕ → ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostPhaseCappedHistory (n : ℕ) : ℝ :=
  finiteAlternatingPairing
    (fun j => ghostPhaseCappedVisit (fun p => a p j) (fun p => h p j)
      (fun p => η p j) β (visitCap j))
    (fun j => ghostPhaseCappedEdge (fun p => a p (j + 1)) (fun p => a p j)
      (fun p => h p (j + 1)) (fun p => h p j) β V (edgeCap j))
    (fun z => ∏ p, ghostPhaseRunInitial (a p 0) (β p) (V p) (z p))
    (fun z => ∏ p, ghostPhaseTerminal (a p n) (z p)) n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostPhaseCappedDampedHistory (n : ℕ) : ℝ :=
  finiteAlternatingPairing
    (fun j => ghostPhaseCappedDampedVisit (fun p => a p j) (fun p => h p j)
      (fun p => η p j) β (fun p => ρ p j) (visitCap j))
    (fun j => ghostPhaseCappedDampedEdge (fun p => a p (j + 1)) (fun p => a p j)
      (fun p => h p (j + 1)) (fun p => h p j) β V
      (fun p => ρ p (j + 1)) (fun p => ρ p j) (edgeCap j))
    (fun z => ∏ p, ghostPhaseRunInitial (a p 0) (β p) (V p) (z p))
    (fun z => ∏ p, ghostPhaseTerminal (a p n) (z p)) n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_capped_damped_history_eq (hρ : ∀ p j, ρ p j ≠ 0) (n : ℕ) :
    ghostPhaseCappedDampedHistory a h η β V ρ visitCap edgeCap n =
      ghostPhaseCappedHistory a h η β V visitCap edgeCap n := by
  unfold ghostPhaseCappedDampedHistory ghostPhaseCappedHistory finiteAlternatingPairing
  simp_rw [finite_alternating_action, ghost_phase_capped_visit_diagonal,
    ghost_phase_capped_edge_diagonal]
  refine alternating_visit_edge_diagonal_pairing
    (fun j => ghostPhaseCappedVisit (fun p => a p j) (fun p => h p j)
      (fun p => η p j) β (visitCap j))
    (fun j => ghostPhaseCappedEdge (fun p => a p (j + 1)) (fun p => a p j)
      (fun p => h p (j + 1)) (fun p => h p j) β V (edgeCap j))
    (fun j => ghostPhaseTensorDiagonal (fun p => h p j) (fun p => ρ p j))
    ?_ (fun z => ∏ p, ghostPhaseRunInitial (a p 0) (β p) (V p) (z p))
    (fun z => ∏ p, ghostPhaseTerminal (a p n) (z p)) n ?_ ?_
  · intro j z
    exact ghost_phase_tensor_diagonal_ne_zero _ _ (fun p => hρ p j) z
  · intro z hz
    apply prod_eq_one
    intro p _
    have hp := prod_ne_zero_iff.mp hz p (mem_univ p)
    have hi : ghostPhaseInitial (a p 0) (β p) (z p) ≠ 0 :=
      (mul_ne_zero_iff.mp hp).2
    exact ghost_phase_initial_diagonal_one (a p 0) (h p 0) (β p) (ρ p 0) (z p) hi
  · intro z hz
    apply prod_eq_one
    intro p _
    exact ghost_phase_terminal_diagonal_one (a p n) (h p n) (ρ p n) (z p)
      (prod_ne_zero_iff.mp hz p (mem_univ p))
end History
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finTensorRow {V : Type*} : (n : Nat) →
    {S T : Fin n → Type*} →
    ((g : Fin n) → (T g → V) → S g → V) →
    (((g : Fin n) → T g) → V) → ((g : Fin n) → S g) → V
  | 0, _, _, _, F, _ => F (fun g => Fin.elim0 g)
  | n + 1, _, _, row, F, s =>
      row 0 (fun t => finTensorRow n (fun g => row g.succ)
        (fun u => F (Fin.cons t u)) (Fin.tail s)) (s 0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fin_tensor_row_succ {V : Type*} (n : Nat) {S T : Fin (n + 1) → Type*}
    (row : (g : Fin (n + 1)) → (T g → V) → S g → V)
    (F : ((g : Fin (n + 1)) → T g) → V) (s : (g : Fin (n + 1)) → S g) :
    finTensorRow (n + 1) row F s =
      row 0 (fun t => finTensorRow n (fun g => row g.succ)
        (fun u => F (Fin.cons t u)) (Fin.tail s)) (s 0) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fin_tensor_row_intertwines_on {V : Type*} (n : Nat)
    {S T X Y : Fin n → Type*}
    (rowS : (g : Fin n) → (T g → V) → S g → V)
    (rowX : (g : Fin n) → (Y g → V) → X g → V)
    (source : (g : Fin n) → S g → X g)
    (target : (g : Fin n) → T g → Y g)
    (validS : (g : Fin n) → S g → Prop)
    (validT : (g : Fin n) → T g → Prop)
    (hrow : ∀ g s, validS g s → ∀ G F,
      (∀ t, validT g t → G t = F (target g t)) →
      rowS g G s = rowX g F (source g s))
    (G : ((g : Fin n) → T g) → V) (F : ((g : Fin n) → Y g) → V)
    (hGF : ∀ t, (∀ g, validT g (t g)) → G t = F (fun g => target g (t g)))
    (s : (g : Fin n) → S g) (hs : ∀ g, validS g (s g)) :
    finTensorRow n rowS G s = finTensorRow n rowX F (fun g => source g (s g)) := by
  induction n with
  | zero =>
      change G _ = F _
      have h := hGF (fun g => Fin.elim0 g) (fun g => Fin.elim0 g)
      convert h using 1
      congr 1
      funext g
      exact Fin.elim0 g
  | succ n ih =>
      simp only [fin_tensor_row_succ]
      apply hrow 0 (s 0) (hs 0)
      intro t ht
      apply ih (fun g => rowS g.succ) (fun g => rowX g.succ)
        (fun g => source g.succ) (fun g => target g.succ)
        (fun g => validS g.succ) (fun g => validT g.succ)
        (fun g => hrow g.succ)
      · intro u hu
        have hv : ∀ g, validT g (Fin.cons t u g) := by
          intro g
          refine Fin.cases ?_ (fun j => ?_) g
          · exact ht
          · exact hu j
        have he := hGF (Fin.cons t u) hv
        convert he using 1
        congr 1
        funext g
        refine Fin.cases ?_ (fun j => ?_) g <;> rfl
      · exact fun g => hs g.succ
end
section
open Finset
section Kernel
variable {P : Type*} [Fintype P] [DecidableEq P] {R : P → Type*}
  [∀ p, AddGroup (R p)] [∀ p, Fintype (R p)] [∀ p, DecidableEq (R p)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_raw_step_kernel_visit (a : P → Bool) (h : (p : P) → R p)
    (β : P → ℝ) (η V ρ : ℝ) (hV : V ≠ 0) (cap : ℕ)
    (z w : (p : P) → GhostPhaseState (R p)) :
    globalBirthRawStepKernel (.visit (a := a) h β η V ρ hV cap) z w =
      if (ghostPhasePendingSupport z).card ≤ cap then
        ((∏ p, ghostPhaseDampedVisit (a p) (h p) η (β p) ρ (z p) (w p) : ℝ) : ℂ)
      else 0 := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_raw_step_kernel_edge (a b : P → Bool) (delta : (p : P) → R p)
    (hshared : ∀ p, b p = true ∧ a p = true → delta p = 0)
    {t : ℕ} (source target : Fin t ↪ P)
    (hsource : univ.image source = ghostPhaseActivitySupport a \ ghostPhaseActivitySupport b)
    (htarget : univ.image target = ghostPhaseNewRunSet b a)
    (β : P → ℝ) (ρ V : ℝ) (cap : ℕ) (z w : (p : P) → GhostPhaseState (R p)) :
    globalBirthRawStepKernel (.edge delta hshared source target hsource htarget β ρ V cap) z w =
      if (ghostPhasePendingSupport z).card ≤ cap then
        ((∏ p, (if b p && !(a p) then V⁻¹ else 1) *
          ghostPhaseDampedMovingEdge (b p) (a p) (delta p) (β p) ρ ρ (z p) (w p) : ℝ) : ℂ)
      else 0 := rfl
end Kernel
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteInputMaskedKernel {X 𝕜 : Type*} [Zero 𝕜]
    (C : Nat → X → Prop) (K : Nat → X → X → 𝕜)
    (i : Nat) (z w : X) : 𝕜 := by
  classical
  exact if C i w then K i z w else 0
section
variable
  {X 𝕜 : Type*}
  [sharedInstance1 : CommMonoidWithZero 𝕜]
  (C : Nat → X → Prop)
  (K : Nat → X → X → 𝕜)
  (initial : X → 𝕜)
  (hK : ∀ i z w, ¬ C (i + 1) z → K i z w = 0)
  (hinit : ∀ z, ¬ C 0 z → initial z = 0)
  (n : Nat)
  (x : Fin (n + 1) → X)
include X 𝕜 sharedInstance1 C K initial hK hinit n x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_chronological_prefix_zero_of_cut  (j : Fin (n + 1))
    (hj : ¬ C j.val (x j)) : finiteChronologicalPrefix K initial n x = 0 := by
  classical
  by_cases hzero : j.val = 0
  · have he : j = 0 := Fin.ext hzero
    subst j
    simp only [finiteChronologicalPrefix, hinit (x 0) hj, zero_mul]
  · let i : Fin n := ⟨j.val - 1, by omega⟩
    have hi : i.succ = j := by
      apply Fin.ext
      dsimp [i]
      omega
    have hk : K i.val (x i.succ) (x i.castSucc) = 0 := by
      apply hK
      simpa only [← hi, Fin.val_succ] using hj
    unfold finiteChronologicalPrefix
    rw [prod_eq_zero (mem_univ i) hk, mul_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_chronological_input_masks_collapse  :
    finiteChronologicalPrefix (finiteInputMaskedKernel C K) initial n x =
      finiteChronologicalPrefix K initial n x := by
  classical
  by_cases hcut : ∀ j : Fin (n + 1), C j.val (x j)
  · unfold finiteChronologicalPrefix
    congr 1
    apply prod_congr rfl
    intro j _
    exact if_pos (hcut j.castSucc)
  · obtain ⟨j, hj⟩ := not_forall.mp hcut
    have hmasked : ∀ i z w, ¬ C (i + 1) z → finiteInputMaskedKernel C K i z w = 0 := by
      intro i z w hz
      unfold finiteInputMaskedKernel
      rw [hK i z w hz]
      split_ifs <;> rfl
    rw [finite_chronological_prefix_zero_of_cut C _ initial hmasked hinit n x j hj,
      finite_chronological_prefix_zero_of_cut C K initial hK hinit n x j hj]
end
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def boundedOrderedGhostOperator {P Z : Type*}
    [Fintype Z] [DecidableEq Z] (A D C ν : Z → ℝ) (t B : ℕ)
    (f : BoundedOrderedState P Z t B → ℂ) (s : BoundedOrderedState P Z t B) : ℂ :=
  symmetricOrderedGhostOperator A D C ν B
    (boundedOrderedZeroExtension f s.1) (boundedOrderedTupleToFinite s.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded_ordered_memory_energy_range {Z : Type*} [Fintype Z]
    (ν : Z → ℝ) (B : ℕ) (F : FiniteOrderedTuple Z → ℂ) :
    finiteWeightedEnergy (boundedOrderedMemoryWeight ν)
      (fun q : BoundedOrderedTuple Z B => F (boundedOrderedTupleToFinite q)) =
      ∑ n ∈ range (B + 1),
        (∑ q : Fin n → Z, (∏ j, ν (q j)) * ‖F ⟨n, q⟩‖ ^ 2) / (n.factorial : ℝ) := by
  simpa only [finiteWeightedEnergy, smul_eq_mul, one_div_mul_eq_div] using
    bounded_ordered_memory_smul_sum_range ν B (fun q => ‖F q‖ ^ 2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded_ordered_state_energy_split {P Z : Type*} [Fintype P] [Fintype Z]
    (μ : P → ℝ) (ν : Z → ℝ) (t B : ℕ) (f : BoundedOrderedState P Z t B → ℂ) :
    finiteWeightedEnergy (boundedOrderedStateWeight μ ν) f =
      ∑ active : Fin t → P, (∏ i, μ (active i)) *
        finiteWeightedEnergy (boundedOrderedMemoryWeight ν) (fun q => f (active, q)) := by
  simp only [finiteWeightedEnergy, Fintype.sum_prod_type, boundedOrderedStateWeight,
    mul_sum, mul_assoc]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded_ordered_ghost_symmetric {P Z : Type*} [Fintype Z] [DecidableEq Z]
    (A D C ν : Z → ℝ) (t B : ℕ) (f : BoundedOrderedState P Z t B → ℂ)
    (hf : BoundedOrderedSymmetric f) :
    BoundedOrderedSymmetric (boundedOrderedGhostOperator A D C ν t B f) := by
  intro active N q τ
  exact symmetric_ordered_ghost_operator_symmetric A D C ν B
    (boundedOrderedZeroExtension f active)
    ((boundedOrderedZeroExtension_symmetric_iff f).mpr hf active) N.val q τ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded_ordered_ghost_energy_le {P Z : Type*} [Fintype P] [Fintype Z]
    [DecidableEq Z] (μ : P → ℝ) (A D C ν v : Z → ℝ) (t B : ℕ)
    (hμ : ∀ p, 0 ≤ μ p) (hA : ∀ z, 0 ≤ A z)
    (hν : ∀ z, 0 < ν z) (hv : ∀ z, 0 < v z)
    (hD : ∀ z, A z + |D z| / v z ≤ 1) (hC : ∀ z, A z + |C z| / v z ≤ 1)
    (f : BoundedOrderedState P Z t B → ℂ) (hf : BoundedOrderedSymmetric f) :
    finiteWeightedEnergy (boundedOrderedStateWeight μ ν)
      (boundedOrderedGhostOperator A D C ν t B f) ≤
      Real.exp (∑ z, (|C z| + |D z|) * ν z * v z) *
        finiteWeightedEnergy (boundedOrderedStateWeight μ ν) f := by
  have hlocal (active : Fin t → P) :
      finiteWeightedEnergy (boundedOrderedMemoryWeight ν)
        (fun q => boundedOrderedGhostOperator A D C ν t B f (active, q)) ≤
      Real.exp (∑ z, (|C z| + |D z|) * ν z * v z) *
        finiteWeightedEnergy (boundedOrderedMemoryWeight ν) (fun q => f (active, q)) := by
    have h := symmetric_ordered_ghost_l2_sq_le A D C ν v B hA hν hv hD hC
      (boundedOrderedZeroExtension f active)
      ((boundedOrderedZeroExtension_symmetric_iff f).mpr hf active)
    rw [← bounded_ordered_memory_energy_range, ← bounded_ordered_memory_energy_range] at h
    have hext (q : BoundedOrderedTuple Z B) :
        boundedOrderedZeroExtension f active (boundedOrderedTupleToFinite q) = f (active, q) :=
      boundedOrderedZeroExtension_apply f (active, q)
    simpa only [boundedOrderedGhostOperator, hext] using h
  rw [bounded_ordered_state_energy_split, bounded_ordered_state_energy_split, mul_sum]
  apply sum_le_sum
  intro active _
  calc
    _ ≤ (∏ i, μ (active i)) *
        (Real.exp (∑ z, (|C z| + |D z|) * ν z * v z) *
          finiteWeightedEnergy (boundedOrderedMemoryWeight ν) (fun q => f (active, q))) :=
      mul_le_mul_of_nonneg_left (hlocal active) (prod_nonneg fun i _ => hμ (active i))
    _ = _ := by ring
end
section
end
section
open Finset Classical
section
variable
  {I : Type*}
  [sharedInstance1 : Fintype I]
  {X : I → Type*}
  (E : ∀ i, X i → Type*)
  [sharedInstance4 : ∀ i x, Fintype (E i x)]
  (weight : ∀ i x, E i x → ℝ)
  (target : ∀ i x, E i x → X i)
  (phase : ∀ x : (∀ i, X i), (∀ i, E i (x i)) → ℂ)
  (hphase : ∀ x e, ‖phase x e‖ ≤ 1)
  (f : (∀ i, X i) → ℂ)
  (x : ∀ i, X i)
include I sharedInstance1 X E sharedInstance4 weight target phase hphase f x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_product_event_norm_le_abs_positive  :
    ‖finiteProductEventAction E weight target phase f x‖ ≤
      finiteProductEventPositive E (fun i x e => |weight i x e|) target (fun y => ‖f y‖) x := by
  unfold finiteProductEventAction finiteProductEventPositive
  refine (norm_sum_le _ _).trans (sum_le_sum fun e _ => ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs, Finset.abs_prod]
  calc
    _ ≤ ((∏ i, |weight i (x i) (e i)|) * 1) * ‖f (fun i => target i (x i) (e i))‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hphase x e)
        (prod_nonneg fun _ _ => abs_nonneg _)) (norm_nonneg _)
    _ = _ := by rw [mul_one]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_product_event_norm_le_abs_positive_re  :
    ‖finiteProductEventAction E weight target phase f x‖ ≤
      (finiteProductEventAction E (fun i x e => |weight i x e|) target (fun _ _ => 1)
        (complexNormEnvelope f) x).re := by
  rw [show complexNormEnvelope f = fun y => (‖f y‖ : ℂ) from rfl,
    ← finite_product_event_positive_cast, Complex.ofReal_re]
  exact finite_product_event_norm_le_abs_positive E weight target phase hphase f x
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_event_path_weight_abs {K X : Type*} (E : K → X → Type*)
    (target : ∀ k x, E k x → X) (w : ∀ k x, E k x → ℝ)
    (ks : List K) (x : X) (p : FiniteEventPath E target ks x) :
    |finiteEventPathWeight E target w ks x p| =
      finiteEventPathWeight E target (fun k x e => |w k x e|) ks x p := by
  induction ks generalizing x with
  | nil => exact abs_one
  | cons k ks ih =>
    rcases p with ⟨e, p⟩
    exact (abs_mul _ _).trans (congrArg (fun a => |w k x e| * a) (ih _ p))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_event_path_norm_le_abs_list_re {K X : Type*}
    (E : K → X → Type*) [∀ k x, Fintype (E k x)]
    (target : ∀ k x, E k x → X) (w : ∀ k x, E k x → ℝ)
    (ks : List K) (phase : ∀ x, FiniteEventPath E target ks x → ℂ)
    (hphase : ∀ x p, ‖phase x p‖ ≤ 1) (f : X → ℂ) (x : X) :
    ‖finiteEventPathAction E target w ks phase f x‖ ≤
      (finiteOperatorListAction
        (finiteLocalEventAction E (fun k x e => |w k x e|) target) ks (complexNormEnvelope f) x).re := by
  rw [← finite_event_path_positive_eq_list]
  let _ := finiteEventPathFintype E target ks x
  have hpos : (finiteEventPathPositive E target (fun k x e => |w k x e|)
      ks (complexNormEnvelope f) x).re =
      ∑ p : FiniteEventPath E target ks x,
        |finiteEventPathWeight E target w ks x p| * ‖f (finiteEventPathTerminal E target ks x p)‖ := by
    simp only [finiteEventPathPositive, complexNormEnvelope, Complex.re_sum, Complex.mul_re,
      Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero, ← finite_event_path_weight_abs]
  rw [hpos]
  unfold finiteEventPathAction
  refine (norm_sum_le _ _).trans (sum_le_sum fun p _ => ?_)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs]
  calc
    _ ≤ (|finiteEventPathWeight E target w ks x p| * 1) *
        ‖f (finiteEventPathTerminal E target ks x p)‖ :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hphase x p) (abs_nonneg _))
        (norm_nonneg _)
    _ = _ := by rw [mul_one]
end
section
open scoped BigOperators
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_product_expectation_split {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] (μ : ∀ i, X i → ℝ)
    (i : I) (f : (∀ j, X j) → ℂ) :
    (∑ x, (finiteProductWeight μ x : ℂ) * f x) =
      ∑ z : (∀ j : {j : I // j ≠ i}, X j.val),
        ((∏ j, μ j.val (z j) : ℝ) : ℂ) *
          ∑ y, (μ i y : ℂ) * f ((Equiv.piSplitAt i X).symm (y, z)) := by
  let E := Equiv.piSplitAt i X
  rw [← E.symm.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro z _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [finite_product_weight_split μ i]
  have hE := E.apply_symm_apply (y, z)
  have hfirst : E.symm (y, z) i = y := congrArg Prod.fst hE
  have hrest : (fun j : {j : I // j ≠ i} => E.symm (y, z) j.val) = z :=
    congrArg Prod.snd hE
  have hprod : (∏ j : {j : I // j ≠ i}, μ j.val (E.symm (y, z) j.val)) =
      ∏ j, μ j.val (z j) := congrArg (fun q => ∏ j, μ j.val (q j)) hrest
  rw [hfirst, hprod, Complex.ofReal_mul]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_product_weight_sum_one {I : Type*} [Fintype I] [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] (μ : ∀ i, X i → ℝ)
    (hmass : ∀ i, ∑ x, μ i x = 1) :
    ∑ x, finiteProductWeight μ x = 1 := by
  classical
  unfold finiteProductWeight
  rw [← Fintype.prod_sum]
  exact Finset.prod_eq_one (fun i _ => hmass i)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_product_value_split {I M : Type*} [Fintype I] [DecidableEq I]
    [CommMonoid M] {X : I → Type*} (v : ∀ i, X i → M) (i : I) (x : ∀ j, X j) :
    (∏ j, v j (x j)) = v i (x i) * ∏ j : {j : I // j ≠ i}, v j.val (x j.val) := by
  have h := Fintype.prod_subtype_mul_prod_subtype (fun j => j = i) (fun j => v j (x j))
  have heq (j : {j : I // j = i}) : v j.val (x j.val) = v i (x i) := by
    rcases j with ⟨j, rfl⟩
    rfl
  simpa only [Fintype.prod_unique, heq] using h.symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_product_value_expectation_split {I M : Type*} [Fintype I] [DecidableEq I]
    [CommMonoid M] {X : I → Type*} [∀ i, Fintype (X i)]
    (μ : ∀ i, X i → ℝ) (v : ∀ i, X i → M) (i : I) (F : M → ℂ) :
    (∑ x, (finiteProductWeight μ x : ℂ) * F (∏ j, v j (x j))) =
      ∑ z : (∀ j : {j : I // j ≠ i}, X j.val),
        ((∏ j, μ j.val (z j) : ℝ) : ℂ) *
          ∑ y, (μ i y : ℂ) * F (v i y * ∏ j, v j.val (z j)) := by
  rw [finite_product_expectation_split μ i]
  apply Finset.sum_congr rfl
  intro z _
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  congr 2
  let E := Equiv.piSplitAt i X
  have hE := E.apply_symm_apply (y, z)
  have hfirst : E.symm (y, z) i = y := congrArg Prod.fst hE
  have hrest : (fun j : {j : I // j ≠ i} => E.symm (y, z) j.val) = z :=
    congrArg Prod.snd hE
  rw [finite_product_value_split v i, hfirst]
  congr 1
  exact congrArg (fun q => ∏ j, v j.val (q j)) hrest
end
section
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_fiber_pushforward_sum {X I : Type*} [Fintype X] [Fintype I]
    (π : X → I) (a : X → ℂ) (K : I → ℂ) :
    (∑ i, (∑ x ∈ Finset.univ.filter (fun x => π x = i), a x) * K i) =
      ∑ x, a x * K (π x) := by
  classical
  simp only [Finset.sum_filter, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro x hx
  simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_fiber_pushforward_bilinear {X Y I J : Type*}
    [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    (π : X → I) (τ : Y → J) (a : X → ℂ) (b : Y → ℂ) (K : I → J → ℂ) :
    (∑ i, ∑ j,
      (∑ x ∈ Finset.univ.filter (fun x => π x = i), a x) *
      (∑ y ∈ Finset.univ.filter (fun y => τ y = j), b y) * K i j) =
      ∑ x, ∑ y, a x * b y * K (π x) (τ y) := by
  classical
  calc
    _ = ∑ i, (∑ x ∈ Finset.univ.filter (fun x => π x = i), a x) *
        ∑ j, (∑ y ∈ Finset.univ.filter (fun y => τ y = j), b y) * K i j := by
      apply Finset.sum_congr rfl
      intro i hi
      conv_rhs => rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j hj
      exact mul_assoc _ _ _
    _ = ∑ i, (∑ x ∈ Finset.univ.filter (fun x => π x = i), a x) *
        ∑ y, b y * K i (τ y) := by simp_rw [finite_fiber_pushforward_sum]
    _ = ∑ y, ∑ i, (∑ x ∈ Finset.univ.filter (fun x => π x = i), a x) *
        (b y * K i (τ y)) := by
      simp only [Finset.mul_sum]
      rw [Finset.sum_comm]
    _ = ∑ y, ∑ x, a x * (b y * K (π x) (τ y)) := by
      apply Finset.sum_congr rfl
      intro y hy
      exact finite_fiber_pushforward_sum π a (fun i => b y * K i (τ y))
    _ = _ := by rw [Finset.sum_comm]; simp only [mul_assoc]
end
section
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weighted_fiber_mass_le_of_atom_bound {X I : Type*} [Fintype X]
    (π : X → I) (n : I → ℕ) (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x)
    {C P : ℝ} (hC : 0 ≤ C) (hP : 0 < P)
    (hlower : ∀ x, P ≤ (n (π x) : ℝ))
    (hatom : ∀ m : ℕ,
      (∑ x ∈ Finset.univ.filter (fun x => n (π x) = m), μ x) ≤ C / (m : ℝ))
    (i : I) :
    (∑ x ∈ Finset.univ.filter (fun x => π x = i), μ x) ≤ C / P := by
  classical
  by_cases hi : ∃ x, π x = i
  · obtain ⟨x, hx⟩ := hi
    have hPi : P ≤ (n i : ℝ) := by simpa only [hx] using hlower x
    have hs : Finset.univ.filter (fun x => π x = i) ⊆
        Finset.univ.filter (fun x => n (π x) = n i) := by
      intro y hy
      obtain ⟨hyU, hyi⟩ := Finset.mem_filter.mp hy
      exact Finset.mem_filter.mpr ⟨hyU, congrArg n hyi⟩
    calc
      _ ≤ ∑ x ∈ Finset.univ.filter (fun x => n (π x) = n i), μ x :=
        Finset.sum_le_sum_of_subset_of_nonneg hs (fun x _ _ => hμ x)
      _ ≤ C / (n i : ℝ) := hatom (n i)
      _ ≤ C / P := div_le_div_of_nonneg_left hC hP hPi
  · have he : Finset.univ.filter (fun x => π x = i) = ∅ := by
      apply Finset.filter_eq_empty_iff.mpr
      intro x hx hxi
      exact hi ⟨x, hxi⟩
    rw [he, Finset.sum_empty]
    exact div_nonneg hC hP.le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weighted_fiber_energy_le_of_atom_bound {X I : Type*} [Fintype X]
    (values : Finset I) (π : X → I) (n : I → ℕ)
    (μ : X → ℝ) (hμ : ∀ x, 0 ≤ μ x) (f : X → ℂ)
    {C P : ℝ} (hC : 0 ≤ C) (hP : 0 < P)
    (hlower : ∀ x, P ≤ (n (π x) : ℝ))
    (hatom : ∀ m : ℕ,
      (∑ x ∈ Finset.univ.filter (fun x => n (π x) = m), μ x) ≤ C / (m : ℝ)) :
    (∑ i ∈ values,
      ‖∑ x ∈ Finset.univ.filter (fun x => π x = i), (μ x : ℂ) * f x‖ ^ 2) ≤
      (C / P) * ∑ x, μ x * ‖f x‖ ^ 2 :=
  finite_weighted_fiber_energy_le values π μ hμ f (div_nonneg hC hP.le)
    (fun i _ => weighted_fiber_mass_le_of_atom_bound π n μ hμ hC hP hlower hatom i)
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem hoeffding_retained_choose_mul_le (M m ell j : ℕ)
    (hmj : m ≤ j) (hjM : j + ell ≤ M) :
    (M - m - ell).choose (j - m) * (m + ell).choose m ≤ M.choose j := by
  have hsum := Nat.add_choose_eq (M - m - ell) (m + ell) j
  have hadd : M - m - ell + (m + ell) = M := by omega
  rw [hadd] at hsum
  rw [hsum]
  exact single_le_sum (f := fun ij : ℕ × ℕ => (M - m - ell).choose ij.1 * (m + ell).choose ij.2) (fun _ _ => Nat.zero_le _)
    (show (j - m, m) ∈ antidiagonal j from by
      rw [Finset.HasAntidiagonal.mem_antidiagonal]
      omega)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem hoeffding_probe_power_le_choose (m ell : ℕ) :
    m ^ ell ≤ ell ^ ell * (m + ell).choose m := by
  have h := Nat.pow_sub_le_descFactorial (m + ell) ell
  have hsub : m + ell + 1 - ell = m + 1 := by omega
  rw [hsub, Nat.descFactorial_eq_factorial_mul_choose] at h
  calc
    m ^ ell ≤ (m + 1) ^ ell := Nat.pow_le_pow_left (by omega) ell
    _ ≤ ell.factorial * (m + ell).choose ell := h
    _ ≤ ell ^ ell * (m + ell).choose ell :=
      Nat.mul_le_mul_right _ (Nat.factorial_le_pow ell)
    _ = _ := by rw [Nat.choose_symm_add]
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def repeatedBigUnbannedRowAction {G : Type*} [Fintype G]
    {P : G → Finset ℕ} {J ell : ℕ} (V : G → ℝ) (C : G → Finset (Fin J)) (ζ : ℝ)
    (K : RepeatedBigLists P J ell → RepeatedBigLists P J ell → PhysicalAuxLabels P C → ℂ)
    (f : RepeatedBigLists P J ell → ℂ) : RepeatedBigLists P J ell → ℂ :=
  fun source => ∑ target, (∑ aux,
    repeatedBigUnbannedKernel V (fun _ _ => 1) C ζ K aux source target) * f target
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateFullPSet (c L : ℝ) : Finset ℕ :=
  candidateSmallPSet c L (16 * Real.exp L + 1)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateFullOrdinaryWindowMass (c L q : ℝ) (r jStar : ℕ) : ℝ :=
  ∑ p ∈ candidateFullPSet c L, candidatePWeight c L q p *
    ∑ n ∈ arithmeticProductWindow p (Real.exp L), candidateQWeight c L r jStar n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_full_P_set_nonzero {c L : ℝ} {p : ℕ}
    (hp : p ∈ candidateFullPSet c L) : p ≠ 0 :=
  candidate_small_P_set_nonzero hp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_full_ordinary_window_split (c L q : ℝ) (r jStar : ℕ)
    (hr : 0 < r) (hj : 0 < jStar) :
    candidateFullOrdinaryWindowMass c L q r jStar =
      ∑ p ∈ candidateFullPSet c L,
        ∑ y : ∀ slot, candidateQRestChoices c L r jStar hr slot,
          (candidatePWeight c L q p / ((r.factorial : ℝ)^(candidateQIndices c L).card)) *
            ((primeProductWindow (candidateQBand (c * L) 0)
              ((p * orderedSlotProduct (candidateQRestChoices c L r jStar hr) y : ℕ) : ℝ)
              (Real.exp L)).card : ℝ) := by
  classical
  unfold candidateFullOrdinaryWindowMass
  apply sum_congr rfl
  intro p hp
  simp only [candidateQWeight]
  rw [ordered_slot_arithmetic_window_split _ (candidateFreeSlot c L r hr) _
    (candidate_full_P_set_nonzero hp), candidate_Q_free_choice c L r jStar hr hj, mul_sum]
  apply sum_congr rfl
  intro y _
  change candidatePWeight c L q p *
    (((primeProductWindow (candidateQBand (c * L) 0)
      ((p * orderedSlotProduct (candidateQRestChoices c L r jStar hr) y : ℕ) : ℝ)
      (Real.exp L)).card : ℝ) / ((r.factorial : ℝ)^(candidateQIndices c L).card)) = _
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_Q_rest_product_nonzero (c L : ℝ) (r jStar : ℕ) (hr : 0 < r)
    (y : ∀ slot, candidateQRestChoices c L r jStar hr slot) :
    orderedSlotProduct (candidateQRestChoices c L r jStar hr) y ≠ 0 := by
  apply Finset.prod_ne_zero_iff.mpr
  intro slot _
  exact candidate_Q_slot_nonzero c L r jStar slot.val (y slot).property
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_small_P_harmonic_le_total {c L q : ℝ}
    (hcL : 0 ≤ c * L) (hq : 0 ≤ q) (X : ℝ) :
    candidateSmallPHarmonicMass c L q X ≤ candidateOneMarkedHarmonicMass c L q := by
  have hnonneg (n : ℕ) : 0 ≤ candidatePHarmonicTerm c L q n := by
    exact div_nonneg
      (marked_divisor_weight_nonneg _ _ hq _ _
        (fun _ _ => sum_nonneg (fun _ _ => by positivity)) _)
      (Nat.cast_nonneg n)
  change (∑' n : Nat.factoredNumbers ((candidatePIndices c L).biUnion (candidatePBand (c * L))),
    if (n.val : ℝ) < X then candidatePHarmonicTerm c L q n.val else 0) ≤
    ∑' n : Nat.factoredNumbers ((candidatePIndices c L).biUnion (candidatePBand (c * L))),
      candidatePHarmonicTerm c L q n.val
  apply hasSum_le _ (candidate_small_P_harmonic_summable hcL q X).hasSum
    (candidate_P_harmonic_summable hcL q).hasSum
  intro n
  split_ifs
  · exact le_rfl
  · exact hnonneg n.val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_full_P_harmonic_sum_le_total {c L q : ℝ}
    (hcL : 0 ≤ c * L) (hq : 0 ≤ q) :
    (∑ p ∈ candidateFullPSet c L, candidatePWeight c L q p / (p : ℝ)) ≤
      candidateOneMarkedHarmonicMass c L q := by
  rw [candidateFullPSet, candidate_small_P_weight_harmonic_sum]
  exact candidate_small_P_harmonic_le_total hcL hq _
end
section
open Finset Filter
open scoped Topology
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_coefficient_full_convolution_of_free (c L q : ℝ) (r jStar : ℕ)
    (hfree : ∀ n, candidateQWeight c L r jStar n ≠ 0 →
      n ≠ 0 ∧ Disjoint n.primeFactors
        ((candidatePIndices c L).biUnion (candidatePBand (c * L)))) :
    candidateCoefficientWindowMass c L q r jStar =
      ∑ p ∈ candidateSmallPSet c L (16 * Real.exp L + 1),
        candidatePWeight c L q p *
          ∑ n ∈ arithmeticProductWindow p (Real.exp L), candidateQWeight c L r jStar n := by
  symm
  apply supported_free_window_convolution_eq
    ((candidatePIndices c L).biUnion (candidatePBand (c * L)))
    (candidateSmallPSet c L (16 * Real.exp L + 1))
    (candidatePWeight c L q) (candidateQWeight c L r jStar)
    (candidateCoefficient c L q r jStar) (Real.exp L)
  · intro p hp
    exact ((mem_candidateSmallPSet_iff c L _ p).mp hp).2
  · exact hfree
  · intro p hp n hn
    exact candidate_coefficient_mul_of_free c L q r jStar
      ((mem_candidateSmallPSet_iff c L _ p).mp hp).2 (hfree n hn).1 (hfree n hn).2
  · intro u hu hWu
    let P := (candidatePIndices c L).biUnion (candidatePBand (c * L))
    let p := primePoolPart P u
    let n := primePoolFreePart P u
    have hurange : Real.exp L < (u : ℝ) ∧ (u : ℝ) ≤ 16 * Real.exp L := by
      simpa only [one_mul] using
        (mem_arithmeticProductWindow_iff one_ne_zero (Real.exp L)).mp hu
    have hu0 : u ≠ 0 := by
      have hpos : (0 : ℝ) < u := (Real.exp_pos L).trans hurange.1
      exact_mod_cast ne_of_gt hpos
    have hpu : p ≤ u := Nat.le_of_dvd (Nat.pos_of_ne_zero hu0) (primePoolPart_dvd P u)
    have hpSupport : p ∈ Nat.factoredNumbers P := primePoolPart_mem_factoredNumbers P u
    have hpn : p * n = u := primePoolPart_mul_primePoolFreePart P u
    have hp : p ∈ candidateSmallPSet c L (16 * Real.exp L + 1) := by
      apply (mem_candidateSmallPSet_iff c L _ p).mpr
      refine ⟨?_, hpSupport⟩
      have hpuR : (p : ℝ) ≤ u := Nat.cast_le.mpr hpu
      linarith [hurange.2]
    have hn : n ∈ arithmeticProductWindow p (Real.exp L) := by
      apply (mem_arithmeticProductWindow_iff (primePoolPart_ne_zero P u) (Real.exp L)).mpr
      change Real.exp L < (p * n : ℕ) ∧ (p * n : ℕ) ≤ 16 * Real.exp L
      simpa only [hpn] using hurange
    exact ⟨p, hp, n, hn, left_ne_zero_of_mul hWu, hpn⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_coefficient_full_convolution {c : ℝ} (hc : 0 < c) :
    ∀ᶠ L : ℝ in atTop, ∀ (q : ℝ) (r jStar : ℕ),
      candidateCoefficientWindowMass c L q r jStar =
        ∑ p ∈ candidateSmallPSet c L (16 * Real.exp L + 1),
          candidatePWeight c L q p *
            ∑ n ∈ arithmeticProductWindow p (Real.exp L), candidateQWeight c L r jStar n := by
  filter_upwards [eventually_candidate_P_pool_below_rough_cutoff hc,
    eventually_ge_atTop (0 : ℝ)] with L hpool hL
  intro q r jStar
  apply candidate_coefficient_full_convolution_of_free
  intro n hn
  obtain ⟨x, hx⟩ := ordered_slot_weight_ne_zero_support _ _ hn
  refine ⟨?_, ?_⟩
  · rw [← hx]
    exact prod_ne_zero_iff.mpr
      (fun slot _ => candidate_Q_slot_nonzero c L r jStar slot (x slot).property)
  · rw [← hx]
    exact candidate_Q_tuple_primeFactors_disjoint (mul_nonneg hc.le hL) hpool x
end
section
open Finset
open scoped Classical
section Paths
variable {P : Type*} [Fintype P] [DecidableEq P] {R : P → Type*}
  [∀ p, AddGroup (R p)] [∀ p, DecidableEq (R p)]
  (a : ℕ → P → Bool) (steps : ∀ i, GlobalBirthRawStep (R := R) (a i) (a (i + 1)))
end Paths
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birth_pool_sum_eq_ambient_mask {P : Type*} [Fintype P] [DecidableEq P]
    (U : Finset P) (m : ℕ) (F : (Fin m → P) → ℂ) :
    (∑ f : Fin m ↪ U, F (fun j => (f j).val)) =
      ∑ f : Fin m → P, if Function.Injective f ∧ (∀ j, f j ∈ U) then F f else 0 := by
  rw [← sum_filter]
  apply sum_bij (fun f _ => fun j => (f j).val)
  · intro f _
    refine mem_filter.mpr ⟨mem_univ _, ?_, fun j => (f j).property⟩
    intro j k hjk
    exact f.injective (Subtype.ext hjk)
  · intro f _ g _ hfg
    apply Function.Embedding.ext
    intro j
    exact Subtype.ext (congrFun hfg j)
  · intro f hf
    have hv := (mem_filter.mp hf).2
    refine ⟨⟨fun j => ⟨f j, hv.2 j⟩, ?_⟩, mem_univ _, rfl⟩
    intro j k hjk
    exact hv.1 (congrArg Subtype.val hjk)
  · intro f _
    rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birth_pool_batch_sum_eq_ambient_mask {P : Type*} [Fintype P] [DecidableEq P]
    (U : Finset P) (F : ∀ m, (Fin m → P) → ℂ) :
    (∑ m ∈ range (U.card + 1), ∑ f : Fin m ↪ U, F m (fun j => (f j).val)) =
      ∑ m ∈ range (Fintype.card P + 1), ∑ f : Fin m → P,
        if Function.Injective f ∧ (∀ j, f j ∈ U) then F m f else 0 := by
  simp_rw [birth_pool_sum_eq_ambient_mask]
  apply sum_subset (range_mono (Nat.add_le_add_right (card_le_univ U) 1))
  intro m _ hm
  apply sum_eq_zero
  intro f _
  apply if_neg
  intro hf
  let e : Fin m ↪ U := ⟨fun j => ⟨f j, hf.2 j⟩, fun _ _ h => hf.1 (congrArg Subtype.val h)⟩
  have hcard : m ≤ U.card := by
    simpa only [Fintype.card_fin, Fintype.card_coe] using Fintype.card_le_of_embedding e
  exact hm (mem_range.mpr (Nat.lt_succ_of_le hcard))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def globalBirthGhostVisitAmbientRow {P : Type*} [Fintype P] [DecidableEq P]
    {R : P → Type*} [∀ p, DecidableEq (R p)] {N : ℕ}
    (h : (p : P) → R p) (β : P → ℝ) (η V ρ : ℝ) (cap : ℕ)
    (H : Finset P) (old : Fin N → Σ p, R p)
    (G : Finset P → FiniteOrderedTuple (Σ p, R p) → ℂ) : ℂ :=
  ∑ T ∈ (globalBirthVisitZeroIndices h old).powerset,
    ∑ m ∈ range (Fintype.card P + 1), ∑ f : Fin m → P,
      if Function.Injective f ∧ (∀ j, f j ∉ H) then
        ((((-η / ρ) ^ T.card * ((1 - η) / ρ ^ 2) ^ (globalBirthVisitZeroIndices h old \ T).card) *
          ((-η * V / ρ) ^ m * (∏ j, β (f j) / V)) / (m.factorial : ℝ) : ℝ) : ℂ) *
        (if (retainedBirthTuple old (univ \ T) (fun j => ⟨f j, h (f j)⟩)).1 ≤ cap then
          G (H ∪ univ.image f) (retainedBirthTuple old (univ \ T) (fun j => ⟨f j, h (f j)⟩))
        else 0)
      else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_ghost_visit_eq_ambient_row {P : Type*} [Fintype P] [DecidableEq P]
    {R : P → Type*} [∀ p, DecidableEq (R p)] {N : ℕ}
    (h : (p : P) → R p) (β : P → ℝ) (η V ρ : ℝ) (cap : ℕ)
    (H : Finset P) (old : Fin N → Σ p, R p)
    (G : Finset P → FiniteOrderedTuple (Σ p, R p) → ℂ) :
    globalBirthGhostVisitRawRow h β η V ρ cap H old G =
      globalBirthGhostVisitAmbientRow h β η V ρ cap H old G := by
  unfold globalBirthGhostVisitRawRow globalBirthGhostVisitAmbientRow
  apply sum_congr rfl
  intro T _
  have hs := birth_pool_batch_sum_eq_ambient_mask (univ \ H)
    (fun m f =>
      ((((-η / ρ) ^ T.card * ((1 - η) / ρ ^ 2) ^ (globalBirthVisitZeroIndices h old \ T).card) *
        ((-η * V / ρ) ^ m * (∏ j, β (f j) / V)) / (m.factorial : ℝ) : ℝ) : ℂ) *
      (if (retainedBirthTuple old (univ \ T) (fun j => ⟨f j, h (f j)⟩)).1 ≤ cap then
        G (H ∪ univ.image f) (retainedBirthTuple old (univ \ T) (fun j => ⟨f j, h (f j)⟩))
      else 0))
  simpa only [← global_visit_birth_range_image, mem_sdiff, mem_univ, true_and] using hs
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_alternating_pairing_conjugate {X : Type*} [Fintype X]
    (e : ℕ → X ≃ X) (G E : ℕ → X → X → ℝ) (f q : X → ℝ) (n : ℕ) :
    finiteAlternatingPairing
      (fun j x y => G j ((e j).symm x) ((e j).symm y))
      (fun j x y => E j ((e (j + 1)).symm x) ((e j).symm y))
      (fun x => f ((e 0).symm x)) (fun x => q ((e n).symm x)) n =
      finiteAlternatingPairing G E f q n := by
  unfold finiteAlternatingPairing
  simp_rw [finite_alternating_action]
  have hK : (fun j x y => ∑ z,
      G (j + 1) ((e (j + 1)).symm x) ((e (j + 1)).symm z) *
        E j ((e (j + 1)).symm z) ((e j).symm y)) =
      (fun j x y => (fun u v => ∑ z, G (j + 1) u z * E j z v)
        ((e (j + 1)).symm x) ((e j).symm y)) := by
    funext j x y
    exact (e (j + 1)).symm.sum_comp
      (fun z => G (j + 1) ((e (j + 1)).symm x) z * E j z ((e j).symm y))
  have hF : (fun x => ∑ y, G 0 ((e 0).symm x) ((e 0).symm y) * f ((e 0).symm y)) =
      (fun x => (fun u => ∑ y, G 0 u y * f y) ((e 0).symm x)) := by
    funext x
    exact (e 0).symm.sum_comp (fun y => G 0 ((e 0).symm x) y * f y)
  rw [hK, hF]
  simp_rw [finite_path_action_conjugate_apply e
    (fun j u v => ∑ z, G (j + 1) u z * E j z v)
    (fun u => ∑ y, G 0 u y * f y) n]
  exact (e n).symm.sum_comp (fun x => q x * finitePathAction
    (fun j u v => ∑ z, G (j + 1) u z * E j z v)
    (fun u => ∑ y, G 0 u y * f y) n x)
section Shift
variable {I : Type*} {R : I → Type*} [∀ p, AddGroup (R p)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def ghostPhaseTensorShift (h : (p : I) → R p) :
    ((p : I) → GhostPhaseState (R p)) ≃ ((p : I) → GhostPhaseState (R p)) :=
  Equiv.piCongrRight (fun p => ghostPhaseShift (h p))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_tensor_shift_symm_apply (h : (p : I) → R p)
    (z : (p : I) → GhostPhaseState (R p)) (p : I) :
    (ghostPhaseTensorShift h).symm z p = (ghostPhaseShift (h p)).symm (z p) := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_run_initial_shift_symm {S : Type*} [AddGroup S]
    (a : Bool) (β V : ℝ) (h : S) (z : GhostPhaseState S) :
    ghostPhaseRunInitial a β V ((ghostPhaseShift h).symm z) =
      ghostPhaseRunInitial a β V z := by
  cases a <;> rcases z with _ | (_ | (_ | r)) <;> rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_terminal_shift_symm {S : Type*} [AddGroup S]
    (a : Bool) (h : S) (z : GhostPhaseState S) :
    ghostPhaseTerminal a ((ghostPhaseShift h).symm z) = ghostPhaseTerminal a z := by
  cases a <;> rcases z with _ | (_ | (_ | r)) <;> rfl
variable [Fintype I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_pending_support_tensor_shift_symm (h : (p : I) → R p)
    (z : (p : I) → GhostPhaseState (R p)) :
    ghostPhasePendingSupport ((ghostPhaseTensorShift h).symm z) =
      ghostPhasePendingSupport z := by
  change ghostPhasePendingSupport (fun p => (ghostPhaseShift (h p)).symm (z p)) = _
  simpa only [ghostPhaseShift_symm] using
    ghost_phase_pending_support_shift (fun p => -h p) z
variable [∀ p, Fintype (R p)] [∀ p, DecidableEq (R p)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostPhaseCappedDampedMovingEdge (atgt asrc : I → Bool)
    (delta : (p : I) → R p) (β V ρtgt ρsrc : I → ℝ) (cap : ℕ)
    (z w : (p : I) → GhostPhaseState (R p)) : ℝ :=
  if (ghostPhasePendingSupport z).card ≤ cap then
    ∏ p, (if atgt p && !(asrc p) then (V p)⁻¹ else 1) *
      ghostPhaseDampedMovingEdge (atgt p) (asrc p) (delta p) (β p)
        (ρtgt p) (ρsrc p) (z p) (w p) else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [∀ p, Fintype (R p)] in
theorem ghost_phase_capped_damped_visit_relative_zero (a : I → Bool)
    (h : (p : I) → R p) (η β ρ : I → ℝ) (cap : ℕ)
    (z w : (p : I) → GhostPhaseState (R p)) :
    ghostPhaseCappedDampedVisit a h η β ρ cap
      ((ghostPhaseTensorShift h).symm z) ((ghostPhaseTensorShift h).symm w) =
    ghostPhaseCappedDampedVisit a (fun _ => 0) η β ρ cap z w := by
  unfold ghostPhaseCappedDampedVisit
  rw [ghost_phase_pending_support_tensor_shift_symm]
  split_ifs
  · apply prod_congr rfl
    intro p _
    exact ghost_phase_damped_visit_relative_zero (a p) (h p) (η p) (β p) (ρ p) (z p) (w p)
  · rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_capped_damped_edge_conjugation (atgt asrc : I → Bool)
    (htgt hsrc : (p : I) → R p) (β V ρtgt ρsrc : I → ℝ) (cap : ℕ)
    (z w : (p : I) → GhostPhaseState (R p)) :
    ghostPhaseCappedDampedEdge atgt asrc htgt hsrc β V ρtgt ρsrc cap
      ((ghostPhaseTensorShift htgt).symm z) ((ghostPhaseTensorShift hsrc).symm w) =
    ghostPhaseCappedDampedMovingEdge atgt asrc (fun p => htgt p - hsrc p)
      β V ρtgt ρsrc cap z w := by
  unfold ghostPhaseCappedDampedEdge ghostPhaseCappedDampedMovingEdge
  rw [ghost_phase_pending_support_tensor_shift_symm]
  split_ifs
  · apply prod_congr rfl
    intro p _
    congr 1
    exact ghost_phase_damped_edge_conjugation (atgt p) (asrc p) (htgt p) (hsrc p)
      (β p) (ρtgt p) (ρsrc p) (z p) (w p)
  · rfl
end Shift
section History
variable {I : Type*} [Fintype I] [DecidableEq I] {R : I → Type*}
  [∀ p, AddGroup (R p)] [∀ p, Fintype (R p)] [∀ p, DecidableEq (R p)]
  (a : I → ℕ → Bool) (h : (p : I) → ℕ → R p) (η : I → ℕ → ℝ)
  (β V : I → ℝ) (ρ : I → ℕ → ℝ) (visitCap edgeCap : ℕ → ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def ghostPhaseCappedMovingDampedHistory (n : ℕ) : ℝ :=
  finiteAlternatingPairing
    (fun j => ghostPhaseCappedDampedVisit (fun p => a p j) (fun _ => 0)
      (fun p => η p j) β (fun p => ρ p j) (visitCap j))
    (fun j => ghostPhaseCappedDampedMovingEdge (fun p => a p (j + 1)) (fun p => a p j)
      (fun p => h p (j + 1) - h p j) β V
      (fun p => ρ p (j + 1)) (fun p => ρ p j) (edgeCap j))
    (fun z => ∏ p, ghostPhaseRunInitial (a p 0) (β p) (V p) (z p))
    (fun z => ∏ p, ghostPhaseTerminal (a p n) (z p)) n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_capped_moving_history_eq_absolute (n : ℕ) :
    ghostPhaseCappedMovingDampedHistory a h η β V ρ visitCap edgeCap n =
      ghostPhaseCappedDampedHistory a h η β V ρ visitCap edgeCap n := by
  have he := finite_alternating_pairing_conjugate
    (fun j => ghostPhaseTensorShift (fun p => h p j))
    (fun j => ghostPhaseCappedDampedVisit (fun p => a p j) (fun p => h p j)
      (fun p => η p j) β (fun p => ρ p j) (visitCap j))
    (fun j => ghostPhaseCappedDampedEdge (fun p => a p (j + 1)) (fun p => a p j)
      (fun p => h p (j + 1)) (fun p => h p j) β V
      (fun p => ρ p (j + 1)) (fun p => ρ p j) (edgeCap j))
    (fun z => ∏ p, ghostPhaseRunInitial (a p 0) (β p) (V p) (z p))
    (fun z => ∏ p, ghostPhaseTerminal (a p n) (z p)) n
  simpa only [ghostPhaseCappedMovingDampedHistory, ghostPhaseCappedDampedHistory,
    ghost_phase_capped_damped_visit_relative_zero, ghost_phase_capped_damped_edge_conjugation,
    ghost_phase_tensor_shift_symm_apply, ghost_phase_run_initial_shift_symm,
    ghost_phase_terminal_shift_symm] using he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_capped_moving_history_eq_undamped
    (hρ : ∀ p j, ρ p j ≠ 0) (n : ℕ) :
    ghostPhaseCappedMovingDampedHistory a h η β V ρ visitCap edgeCap n =
      ghostPhaseCappedHistory a h η β V visitCap edgeCap n := by
  rw [ghost_phase_capped_moving_history_eq_absolute,
    ghost_phase_capped_damped_history_eq a h η β V ρ visitCap edgeCap hρ n]
end History
end
section
open Finset
section Joint
variable {N : Nat} {P : Fin N → Type*} [∀ g, Fintype (P g)]
  [∀ g, DecidableEq (P g)] {R : (g : Fin N) → P g → Type*}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev GlobalBirthJointState (R : (g : Fin N) → P g → Type*) :=
  (g : Fin N) → GlobalBirthHistoryState (R g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev GlobalBirthJointPhase (R : (g : Fin N) → P g → Type*) :=
  (g : Fin N) → (p : P g) → GhostPhaseState (R g p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def GlobalBirthJointCoherent (a : (g : Fin N) → P g → Bool)
    (s : GlobalBirthJointState R) : Prop :=
  ∀ g, GlobalBirthMemoryCoherent (ghostPhaseActivitySupport (a g)) (s g).1 (s g).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def globalBirthJointReadout (a : (g : Fin N) → P g → Bool)
    (s : GlobalBirthJointState R) : GlobalBirthJointPhase R :=
  fun g => globalBirthMemoryReadout (ghostPhaseActivitySupport (a g)) (s g).1 (s g).2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def globalBirthJointLength (s : GlobalBirthJointState R) : Nat :=
  ∑ g, (s g).2.1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def globalBirthJointPending (z : GlobalBirthJointPhase R) : Nat :=
  ∑ g, (ghostPhasePendingSupport (z g)).card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def globalBirthJointRawCutoff (cap : Nat) (G : GlobalBirthJointState R → ℂ)
    (s : GlobalBirthJointState R) : ℂ :=
  if globalBirthJointLength s ≤ cap then G s else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def globalBirthJointPhaseCutoff (cap : Nat) (F : GlobalBirthJointPhase R → ℂ)
    (z : GlobalBirthJointPhase R) : ℂ :=
  if globalBirthJointPending z ≤ cap then F z else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_coherent_readout_pending_card {Q : Type*}
    [Fintype Q] [DecidableEq Q] {S : Q → Type*}
    (active born : Finset Q) (q : FiniteOrderedTuple (Σ p, S p))
    (hq : GlobalBirthMemoryCoherent active born q) :
    (ghostPhasePendingSupport (globalBirthMemoryReadout active born q)).card = q.1 := by
  rw [global_birth_coherent_readout_pending_support active born q hq]
  have hinj : Function.Injective (fun j => (q.2 j).1) := hq.label_injective
  rw [Finset.card_image_of_injective _ hinj]
  simp only [card_univ, Fintype.card_fin]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_joint_readout_pending
    (a : (g : Fin N) → P g → Bool) (s : GlobalBirthJointState R)
    (hs : GlobalBirthJointCoherent a s) :
    globalBirthJointPending (globalBirthJointReadout a s) = globalBirthJointLength s := by
  apply Finset.sum_congr rfl
  intro g _
  exact global_birth_coherent_readout_pending_card _ _ _ (hs g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_joint_cutoff_readout
    (a : (g : Fin N) → P g → Bool) (cap : Nat)
    (G : GlobalBirthJointState R → ℂ) (F : GlobalBirthJointPhase R → ℂ)
    (hGF : ∀ s, GlobalBirthJointCoherent a s → G s = F (globalBirthJointReadout a s))
    (s : GlobalBirthJointState R) (hs : GlobalBirthJointCoherent a s) :
    globalBirthJointRawCutoff cap G s =
      globalBirthJointPhaseCutoff cap F (globalBirthJointReadout a s) := by
  unfold globalBirthJointRawCutoff globalBirthJointPhaseCutoff
  rw [global_birth_joint_readout_pending a s hs, hGF s hs]
variable [∀ g p, AddGroup (R g p)] [∀ g p, Fintype (R g p)]
  [∀ g p, DecidableEq (R g p)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def globalBirthJointRawRow
    {a b : (g : Fin N) → P g → Bool}
    (step : (g : Fin N) → GlobalBirthRawStep (R := R g) (a g) (b g))
    (cap : Nat) (G : GlobalBirthJointState R → ℂ)
    (s : GlobalBirthJointState R) : ℂ :=
  finTensorRow N (fun g K t => globalBirthRawStepRow (step g)
    (fun H q => K (H, q)) t.1 t.2) (globalBirthJointRawCutoff cap G) s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def globalBirthJointPhaseRow
    {a b : (g : Fin N) → P g → Bool}
    (step : (g : Fin N) → GlobalBirthRawStep (R := R g) (a g) (b g))
    (cap : Nat) (F : GlobalBirthJointPhase R → ℂ)
    (z : GlobalBirthJointPhase R) : ℂ :=
  finTensorRow N (fun g => globalBirthRawStepPhaseRow (step g))
    (globalBirthJointPhaseCutoff cap F) z
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_joint_raw_row_intertwines
    {a b : (g : Fin N) → P g → Bool}
    (step : (g : Fin N) → GlobalBirthRawStep (R := R g) (a g) (b g))
    (cap : Nat) (G : GlobalBirthJointState R → ℂ) (F : GlobalBirthJointPhase R → ℂ)
    (hGF : ∀ s, GlobalBirthJointCoherent b s → G s = F (globalBirthJointReadout b s))
    (s : GlobalBirthJointState R) (hs : GlobalBirthJointCoherent a s) :
    globalBirthJointRawRow step cap G s =
      globalBirthJointPhaseRow step cap F (globalBirthJointReadout a s) := by
  unfold globalBirthJointRawRow globalBirthJointPhaseRow globalBirthJointReadout
  apply fin_tensor_row_intertwines_on N
    (S := fun g => GlobalBirthHistoryState (R g))
    (T := fun g => GlobalBirthHistoryState (R g))
    (X := fun g => (p : P g) → GhostPhaseState (R g p))
    (Y := fun g => (p : P g) → GhostPhaseState (R g p))
    (fun g K t => globalBirthRawStepRow (step g) (fun H q => K (H, q)) t.1 t.2)
    (fun g => globalBirthRawStepPhaseRow (step g))
    (fun g t => globalBirthMemoryReadout (ghostPhaseActivitySupport (a g)) t.1 t.2)
    (fun g t => globalBirthMemoryReadout (ghostPhaseActivitySupport (b g)) t.1 t.2)
    (fun g t => GlobalBirthMemoryCoherent (ghostPhaseActivitySupport (a g)) t.1 t.2)
    (fun g t => GlobalBirthMemoryCoherent (ghostPhaseActivitySupport (b g)) t.1 t.2)
  · intro g t ht K L hKL
    exact global_birth_raw_step_intertwines (step g) t.1 t.2 ht
      (fun H q => K (H, q)) L (fun H q hq _ => hKL (H, q) hq)
  · intro t ht
    exact global_birth_joint_cutoff_readout b cap G F hGF t ht
  · exact hs
end Joint
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fin_tensor_row_kernel (n : Nat) {S T : Fin n → Type*} [∀ g, Fintype (T g)]
    (K : (g : Fin n) → T g → S g → ℂ)
    (F : ((g : Fin n) → T g) → ℂ) (s : (g : Fin n) → S g) :
    finTensorRow n (fun g G w => ∑ z, K g z w * G z) F s =
      ∑ z, (∏ g, K g (z g) (s g)) * F z := by
  classical
  induction n with
  | zero =>
      simp only [finTensorRow, Fintype.prod_empty, one_mul, Fintype.sum_unique]
      exact congrArg F (Subsingleton.elim _ _)
  | succ n ih =>
      simp only [finTensorRow, ih, mul_sum]
      rw [← (Fin.consEquiv T).sum_comp]
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro t _
      apply sum_congr rfl
      intro u _
      simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ,
        Fin.cons_zero, Fin.cons_succ, Fin.tail]
      rw [mul_assoc]
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_alternating_pairing_complex_trace {X : Type*} [Fintype X]
    (G E : ℕ → X → X → ℝ) (f q : X → ℝ) (n : ℕ) :
    (finiteAlternatingPairing G E f q n : ℂ) =
      ∑ x : Fin (2 * n + 2) → X,
        (q (x (Fin.last (2 * n + 1))) : ℂ) *
          ((f (x 0) : ℂ) * ∏ j : Fin (2 * n + 1),
            ((finiteAlternatingKernel G E j.val (x j.succ) (x j.castSucc) : ℝ) : ℂ)) := by
  have ht := (finite_chronological_trace_expansion
    (finiteAlternatingKernel G E) f q (2 * n + 1)).symm
  simpa only [finiteAlternatingPairing, finiteChronologicalPrefix,
    Complex.ofReal_sum, Complex.ofReal_mul, Complex.ofReal_prod] using
    congrArg (fun r : ℝ => (r : ℂ)) ht
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem complex_trace_eq_real_alternating {X : Type*} [Fintype X]
    (G E : ℕ → X → X → ℝ) (K : ℕ → X → X → ℂ)
    (f q : X → ℝ) (n : ℕ)
    (hK : ∀ j < 2 * n + 1, ∀ z w,
      K j z w = ((finiteAlternatingKernel G E j z w : ℝ) : ℂ)) :
    (∑ x : Fin (2 * n + 2) → X,
      (q (x (Fin.last (2 * n + 1))) : ℂ) *
        ((f (x 0) : ℂ) * ∏ j : Fin (2 * n + 1), K j.val (x j.succ) (x j.castSucc))) =
      (finiteAlternatingPairing G E f q n : ℂ) := by
  rw [finite_alternating_pairing_complex_trace]
  apply sum_congr rfl
  intro x _
  congr 2
  apply prod_congr rfl
  intro j _
  exact hK j.val j.isLt _ _
end
section
open Finset
section Ledger
variable {K L X : Type*} (E : K → X → Type*)
  (target : ∀ k x, E k x → X) (update : ∀ k, L → (x : X) → E k x → L)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def finiteLedgerEventTarget (k : K) (s : L × X) (e : E k s.2) : L × X :=
  (update k s.1 s.2 e, target k s.2 e)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def finiteEventPathLedger : ∀ ks, L → (x : X) → FiniteEventPath E target ks x → L
  | [], l, _, _ => l
  | k :: ks, l, x, ⟨e, p⟩ =>
      finiteEventPathLedger ks (update k l x e) (target k x e) p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def finiteLedgerEventPathEquiv : ∀ ks (l : L) (x : X),
    FiniteEventPath (fun k (s : L × X) => E k s.2)
      (finiteLedgerEventTarget E target update) ks (l, x) ≃ FiniteEventPath E target ks x
  | [], _, _ => Equiv.refl _
  | k :: ks, l, x =>
      Equiv.sigmaCongrRight (fun e : E k x =>
        finiteLedgerEventPathEquiv ks (update k l x e) (target k x e))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_ledger_event_path_terminal (ks : List K) (l : L) (x : X)
    (p : FiniteEventPath (fun k (s : L × X) => E k s.2)
      (finiteLedgerEventTarget E target update) ks (l, x)) :
    finiteEventPathTerminal (fun k (s : L × X) => E k s.2)
      (finiteLedgerEventTarget E target update) ks (l, x) p =
    (finiteEventPathLedger E target update ks l x (finiteLedgerEventPathEquiv E target update ks l x p),
      finiteEventPathTerminal E target ks x (finiteLedgerEventPathEquiv E target update ks l x p)) := by
  induction ks generalizing l x with
  | nil => rfl
  | cons k ks ih =>
      rcases p with ⟨e, p⟩
      exact ih (update k l x e) (target k x e) p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_ledger_event_path_weight (w : ∀ k x, E k x → ℝ)
    (ks : List K) (l : L) (x : X)
    (p : FiniteEventPath (fun k (s : L × X) => E k s.2)
      (finiteLedgerEventTarget E target update) ks (l, x)) :
    finiteEventPathWeight (fun k (s : L × X) => E k s.2)
      (finiteLedgerEventTarget E target update) (fun k s => w k s.2) ks (l, x) p =
      finiteEventPathWeight E target w ks x (finiteLedgerEventPathEquiv E target update ks l x p) := by
  induction ks generalizing l x with
  | nil => rfl
  | cons k ks ih =>
      rcases p with ⟨e, p⟩
      exact congrArg (w k x e * ·) (ih (update k l x e) (target k x e) p)
variable [∀ k x, Fintype (E k x)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_ledger_event_path_action_memory
    (w : ∀ k x, E k x → ℝ) (ks : List K)
    (phase : ∀ s : L × X, FiniteEventPath (fun k s => E k s.2)
      (finiteLedgerEventTarget E target update) ks s → ℂ)
    (F : X → ℂ) (l : L) (x : X) :
    finiteEventPathAction (fun k (s : L × X) => E k s.2)
      (finiteLedgerEventTarget E target update) (fun k s => w k s.2) ks phase
      (fun s => F s.2) (l, x) =
    finiteEventPathAction E target w ks
      (fun y p => phase (l, y) ((finiteLedgerEventPathEquiv E target update ks l y).symm p)) F x := by
  classical
  let _ := finiteEventPathFintype E target ks x
  let _ := finiteEventPathFintype (fun k (s : L × X) => E k s.2)
    (finiteLedgerEventTarget E target update) ks (l, x)
  unfold finiteEventPathAction
  rw [← (finiteLedgerEventPathEquiv E target update ks l x).symm.sum_comp]
  apply sum_congr rfl
  intro p _
  rw [finite_ledger_event_path_weight, finite_ledger_event_path_terminal]
  simp only [Equiv.apply_symm_apply]
end Ledger
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalGhostRetention {P : Type*} (n : P → ℕ) (q ρ : ℝ)
    (z : UnrestrictedResidueParticle n) : ℝ :=
  if unrestrictedResidueHit z then q / ρ ^ 2 else 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalGhostTermination {P : Type*} (n : P → ℕ) (q ρ : ℝ)
    (z : UnrestrictedResidueParticle n) : ℝ :=
  if unrestrictedResidueHit z then -((1 - q) / ρ) else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalGhostBirth {P : Type*} (n : P → ℕ) (q ρ V : ℝ)
    (z : UnrestrictedResidueParticle n) : ℝ :=
  if unrestrictedResidueHit z then -((1 - q) * V / ρ) else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_ghost_exponent_eq {P : Type*} [Fintype P]
    (n : P → ℕ) [∀ p, NeZero (n p)] (μ : P → ℝ)
    (q ρ V v : ℝ) (hq : q ≤ 1) (hρ : 0 ≤ ρ) (hV : 0 ≤ V) :
    (∑ z : UnrestrictedResidueParticle n,
      (|physicalGhostBirth n q ρ V z| + |physicalGhostTermination n q ρ z|) *
        unrestrictedResidueWeight μ z * v) =
      ((1 - q) * V / ρ + (1 - q) / ρ) * v * ∑ p, μ p := by
  have hη : 0 ≤ 1 - q := sub_nonneg.mpr hq
  have hD : 0 ≤ (1 - q) / ρ := div_nonneg hη hρ
  have hC : 0 ≤ (1 - q) * V / ρ := div_nonneg (mul_nonneg hη hV) hρ
  rw [Fintype.sum_sigma]
  calc
    _ = ∑ p, (((1 - q) * V / ρ + (1 - q) / ρ) * μ p * v) := by
      apply sum_congr rfl
      intro p _
      rw [sum_eq_single (0 : ZMod (n p))]
      · simp [physicalGhostBirth, physicalGhostTermination, unrestrictedResidueHit,
          unrestrictedResidueWeight, abs_of_nonneg hC, abs_of_nonneg hD]
      · intro r _ hr
        simp [physicalGhostBirth, physicalGhostTermination, unrestrictedResidueHit, hr]
      · simp
    _ = _ := by
      rw [mul_sum]
      apply sum_congr rfl
      intro p _
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalGhostUniformEnergyBound (ρ vmax v : ℝ) : ℝ :=
  Real.exp (2 * (vmax + 1) * v / ρ)
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev BoundedGhostEvent {P Z : Type*} (t B : ℕ)
    (s : BoundedOrderedState P Z t B) :=
  Σ b : Fin (B + 1), Finset (Fin s.2.1.val) × (Fin b.val → Z)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def boundedGhostEventTarget {P Z : Type*} (t B : ℕ)
    (s : BoundedOrderedState P Z t B) (e : BoundedGhostEvent t B s) :
    BoundedOrderedState P Z t B :=
  let q := retainedBirthTuple s.2.2 e.2.1 e.2.2
  if h : q.1 ≤ B then (s.1, ⟨⟨q.1, Nat.lt_succ_of_le h⟩, q.2⟩) else s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def boundedGhostEventWeight {P Z : Type*} (A D C ν : Z → ℝ)
    (t B : ℕ) (s : BoundedOrderedState P Z t B) (e : BoundedGhostEvent t B s) : ℝ :=
  if e.2.1.card + e.1.val ≤ B then
    ((∏ j ∈ e.2.1, A (s.2.2 j)) * (∏ j ∈ univ \ e.2.1, D (s.2.2 j))) *
      (∏ j, C (e.2.2 j) * ν (e.2.2 j)) / (e.1.val.factorial : ℝ)
  else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded_ordered_ghost_eq_event_sum {P Z : Type*}
    [Fintype Z] [DecidableEq Z] (A D C ν : Z → ℝ) (t B : ℕ)
    (f : BoundedOrderedState P Z t B → ℂ) (s : BoundedOrderedState P Z t B) :
    boundedOrderedGhostOperator A D C ν t B f s =
      ∑ e : BoundedGhostEvent t B s, (boundedGhostEventWeight A D C ν t B s e : ℂ) *
        f (boundedGhostEventTarget t B s e) := by
  change symmetricOrderedGhostRow s.2.2 A D C ν B (boundedOrderedZeroExtension f s.1) = _
  unfold symmetricOrderedGhostRow
  rw [Fintype.sum_sigma]
  simp only [Fintype.sum_prod_type]
  rw [← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro b _
  rw [powerset_univ]
  apply sum_congr rfl
  intro retained _
  apply sum_congr rfl
  intro births _
  by_cases h : retained.card + b.val ≤ B
  · simp [boundedGhostEventWeight, boundedGhostEventTarget, retainedBirthTuple,
      boundedOrderedZeroExtension, h]
  · simp [boundedGhostEventWeight, h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem boundedGhostEventWeight_abs {P Z : Type*} (A D C ν : Z → ℝ)
    (hA : ∀ z, 0 ≤ A z) (hν : ∀ z, 0 ≤ ν z) (t B : ℕ)
    (s : BoundedOrderedState P Z t B) (e : BoundedGhostEvent t B s) :
    |boundedGhostEventWeight A D C ν t B s e| =
      boundedGhostEventWeight A (fun z => |D z|) (fun z => |C z|) ν t B s e := by
  unfold boundedGhostEventWeight
  split_ifs
  · simp only [abs_div, abs_mul, abs_prod, abs_of_nonneg (Nat.cast_nonneg e.1.val.factorial : (0 : ℝ) ≤ _)]
    simp only [abs_of_nonneg (hA _), abs_of_nonneg (hν _)]
  · exact abs_zero
end
section
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_tuple_cell_norm_le {I : Type*} [Fintype I] [DecidableEq I]
    (P : I → Finset ℕ) (V : I → ℝ) (i : I)
    (hV : ∀ j, 0 < V j) (hp : ∀ j p, p ∈ P j → 0 < p)
    (hmass : ∀ j, ∑ p ∈ P j, 1 / (p : ℝ) = V j)
    {q : ℕ} (χ : DirichletCharacter ℂ q) (U W : ℝ) {B : ℝ} (hB : 0 ≤ B)
    (hinner : ∀ c : ℕ, 0 < c →
      ‖∑ p ∈ (P i).filter (fun p : ℕ => U < ((c * p : ℕ) : ℝ) ∧ ((c * p : ℕ) : ℝ) ≤ W),
        (1 / (p : ℝ)) • χ (p : ZMod q)‖ ≤ B) :
    ‖∑ x : (∀ j, P j), (finiteProductWeight (physicalLabelLaw V) x : ℂ) *
        (if U < ((∏ j, (x j).val : ℕ) : ℝ) ∧ ((∏ j, (x j).val : ℕ) : ℝ) ≤ W
        then χ ((∏ j, (x j).val : ℕ) : ZMod q) else 0)‖ ≤ B / V i := by
  let μ : ∀ j, P j → ℝ := physicalLabelLaw V
  let F : ℕ → ℂ := fun n => if U < (n : ℝ) ∧ (n : ℝ) ≤ W then χ (n : ZMod q) else 0
  let R := ∀ j : {j : I // j ≠ i}, P j.val
  let c : R → ℕ := fun z => ∏ j, (z j).val
  let ν : R → ℝ := fun z => ∏ j, μ j.val (z j)
  let S : R → Finset ℕ := fun z => (P i).filter (fun p : ℕ =>
    U < ((c z * p : ℕ) : ℝ) ∧ ((c z * p : ℕ) : ℝ) ≤ W)
  have hsplit := finite_product_value_expectation_split μ (fun j (p : P j) => p.val) i F
  change ‖∑ x, (finiteProductWeight μ x : ℂ) * F (∏ j, (x j).val)‖ ≤ B / V i
  rw [hsplit]
  have hrow (z : R) : (∑ y : P i, (μ i y : ℂ) * F (y.val * c z)) =
      ∑ p ∈ S z, (1 / (V i * (p : ℝ))) • χ ((c z * p : ℕ) : ZMod q) := by
    unfold S
    rw [Finset.sum_filter]
    rw [← Finset.sum_coe_sort (P i)]
    apply Finset.sum_congr rfl
    intro y _
    dsimp only [μ, physicalLabelLaw]
    rw [Nat.mul_comm y.val]
    dsimp only [F]
    split_ifs <;> simp only [mul_zero, Complex.real_smul]
  have heq : (∑ z : R, (ν z : ℂ) * ∑ y : P i, (μ i y : ℂ) * F (y.val * c z)) =
      ∑ z : R, (ν z : ℂ) * ∑ p ∈ S z,
        (1 / (V i * (p : ℝ))) • χ ((c z * p : ℕ) : ZMod q) := by
    apply Finset.sum_congr rfl
    intro z _
    rw [hrow]
  change ‖∑ z : R, (ν z : ℂ) * ∑ y : P i, (μ i y : ℂ) * F (y.val * c z)‖ ≤ _
  rw [heq]
  refine prime_band_product_mixture_bound χ S c ν ?_ ?_ (hV i) hB ?_
  · intro z
    exact Finset.prod_nonneg (fun j _ =>
      physical_label_law_nonneg V (fun j => (hV j).le) j.val (z j))
  · have hn := finite_product_weight_sum_one (fun (j : {j : I // j ≠ i}) (p : P j.val) => μ j.val p)
      (fun j => physical_label_law_sum V j.val (hV j.val) (hmass j.val))
    exact le_of_eq hn
  · intro z
    apply hinner
    exact Finset.prod_pos (fun j _ => hp j.val (z j).val (z j).property)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_tuple_cell_bound_of_zero_free (hZ : PrimitiveZeroFreeHalfPlane) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q : ℕ), 0 < q →
      ∀ χ : DirichletCharacter ℂ q, χ ≠ 1 →
      ∀ {I : Type*} [Fintype I] [DecidableEq I],
      ∀ (P : I → Finset ℕ) (V : I → ℝ) (i : I),
      (∀ j, 0 < V j) → (∀ j p, p ∈ P j → 0 < p) →
      (∀ j, ∑ p ∈ P j, 1 / (p : ℝ) = V j) →
      ∀ a b : ℝ, P i = primeBand a b → 2 ≤ a → 0 ≤ b →
      ∀ U W : ℝ, 0 ≤ U → 0 ≤ W →
        ‖∑ x : (∀ j, P j), (finiteProductWeight (physicalLabelLaw V) x : ℂ) *
          (if U < ((∏ j, (x j).val : ℕ) : ℝ) ∧ ((∏ j, (x j).val : ℕ) : ℝ) ≤ W
          then χ ((∏ j, (x j).val : ℕ) : ZMod q) else 0)‖ ≤
            (C / V i) * a ^ (-(1 : ℝ) / 32) * (1 + Real.log q / Real.log a) := by
  obtain ⟨C, hC, hbound⟩ := reciprocal_prime_band_product_interval_bound hZ
  refine ⟨C, hC, ?_⟩
  intro q hq χ hχ I _ _ P V i hV hp hmass a b hPi ha hb U W hU hW
  have hqR : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have hlq : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hqR
  have hla : 0 < Real.log a := Real.log_pos (by linarith)
  have hB : 0 ≤ C * a ^ (-(1 : ℝ) / 32) * (1 + Real.log q / Real.log a) := by positivity
  have h := prime_tuple_cell_norm_le P V i hV hp hmass χ U W hB (fun c hc => by
    rw [hPi]
    simpa only [Nat.cast_mul] using
      hbound q hq χ hχ a b (c : ℝ) U W ha hb (by exact_mod_cast hc) hU hW)
  calc
    _ ≤ (C * a ^ (-(1 : ℝ) / 32) * (1 + Real.log q / Real.log a)) / V i := h
    _ = _ := by ring
end
section
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weighted_indexed_rational_bilinear_bound
    {X Y I : Type*} [Fintype X] [Fintype Y] [Fintype I]
    (a N : ℕ) (π : X → Fin N) (τ : Y → I) (t : I → ℕ)
    (hinj : Function.Injective t) (A : ℤ) (V : ℕ)
    (ht : ∀ i, A ≤ (t i : ℤ) ∧ (t i : ℤ) ≤ A + (V : ℤ))
    (μ : X → ℝ) (ν : Y → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y)
    (f : X → ℂ) (g : Y → ℂ)
    {C D P Q : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hP : 0 < P) (hQ : 0 < Q)
    (hπ : ∀ x, P ≤ (a + (π x).val : ℕ)) (hτ : ∀ y, Q ≤ (t (τ y) : ℝ))
    (hμatom : ∀ m : ℕ,
      (∑ x ∈ Finset.univ.filter (fun x => a + (π x).val = m), μ x) ≤ C / (m : ℝ))
    (hνatom : ∀ m : ℕ,
      (∑ y ∈ Finset.univ.filter (fun y => t (τ y) = m), ν y) ≤ D / (m : ℝ))
    {u : ℤ} {r : ℕ} (hr : 0 < r) (hcop : (r : ℤ).gcd u = 1)
    {β : ℝ} (hβ : |β| ≤ 1 / (r : ℝ) ^ 2) :
    ‖∑ x, ∑ y, ((μ x : ℂ) * f x) * ((ν y : ℂ) * g y) *
      (Complex.exp (Complex.I * (2 * Real.pi *
        (((u : ℝ) / r + β) * t (τ y)) : ℝ))) ^ (a + (π x).val)‖ ^ 2 ≤
      ((1 + 3 * (V : ℝ) / r) *
        (2 * (N : ℝ) + 2 * (r : ℝ) * (1 + Real.log r))) *
          ((C / P) * ∑ x, μ x * ‖f x‖ ^ 2) *
          ((D / Q) * ∑ y, ν y * ‖g y‖ ^ 2) := by
  classical
  let : DecidableEq (Fin N) := Classical.decEq _
  let c : Fin N → ℂ := fun k =>
    ∑ x ∈ Finset.univ.filter (fun x => π x = k), (μ x : ℂ) * f x
  let d : I → ℂ := fun i =>
    ∑ y ∈ Finset.univ.filter (fun y => τ y = i), (ν y : ℂ) * g y
  let K : Fin N → I → ℂ := fun k i =>
    (Complex.exp (Complex.I * (2 * Real.pi * (((u : ℝ) / r + β) * t i) : ℝ))) ^
      (a + k.val)
  let R : ℝ := (1 + 3 * (V : ℝ) / r) *
    (2 * (N : ℝ) + 2 * (r : ℝ) * (1 + Real.log r))
  have hR : 0 ≤ R := by
    have hl : 0 ≤ Real.log (r : ℝ) := Real.log_nonneg (by exact_mod_cast hr)
    dsimp [R]
    positivity
  have hc : (∑ k, ‖c k‖ ^ 2) ≤ (C / P) * ∑ x, μ x * ‖f x‖ ^ 2 := by
    simpa only [c] using
      weighted_fiber_energy_le_of_atom_bound Finset.univ π (fun k => a + k.val)
        μ hμ f hC hP hπ hμatom
  have hd : (∑ i, ‖d i‖ ^ 2) ≤ (D / Q) * ∑ y, ν y * ‖g y‖ ^ 2 :=
    weighted_fiber_energy_le_of_atom_bound Finset.univ τ t ν hν g hD hQ hτ hνatom
  have htinj : Function.Injective (fun i => (t i : ℤ)) := by
    intro i j he
    apply hinj
    change (t i : ℤ) = (t j : ℤ) at he
    exact_mod_cast he
  have hb : ‖∑ k, ∑ i, c k * d i * K k i‖ ^ 2 ≤
      R * (∑ k, ‖c k‖ ^ 2) * ∑ i, ‖d i‖ ^ 2 :=
    rational_phase_integer_interval_bilinear_norm_sq_le (fun i => (t i : ℤ))
      htinj A V ht hr hcop hβ a N c d
  have he : (∑ k, ∑ i, c k * d i * K k i) =
      ∑ x, ∑ y, ((μ x : ℂ) * f x) * ((ν y : ℂ) * g y) * K (π x) (τ y) := by
    simpa only [c, d] using finite_fiber_pushforward_bilinear π τ
      (fun x => (μ x : ℂ) * f x) (fun y => (ν y : ℂ) * g y) K
  change ‖∑ x, ∑ y, ((μ x : ℂ) * f x) * ((ν y : ℂ) * g y) * K (π x) (τ y)‖ ^ 2 ≤ _
  rw [← he]
  apply hb.trans
  exact mul_le_mul (mul_le_mul_of_nonneg_left hc hR) hd
    (Finset.sum_nonneg (fun i _ => sq_nonneg ‖d i‖))
    (mul_nonneg hR (mul_nonneg (div_nonneg hC hP.le)
      (Finset.sum_nonneg (fun x _ => mul_nonneg (hμ x) (sq_nonneg _)))))
end
section
open Finset
open scoped Classical
section
variable
  {G : Type*}
  [sharedInstance1 : Fintype G]
  {P : G → Finset ℕ}
  {J ell : ℕ}
  (V : G → ℝ)
  (b : ∀ g, P g → ℝ)
  (C : G → Finset (Fin J))
  (ζ : ℝ)
  (K q : RepeatedBigLists P J ell → RepeatedBigLists P J ell → PhysicalAuxLabels P C → ℂ)
  (aux : PhysicalAuxLabels P C)
  (source target : RepeatedBigLists P J ell)
include G sharedInstance1 P J ell V b C ζ K q aux source target
end
end
section
open Finset Filter
end
end Bounty
end
