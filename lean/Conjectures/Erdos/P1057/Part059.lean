import Conjectures.Erdos.P1057.Part058

universe u uA uE uF uG uJ uK uP uX uY v w z

section
section
open Finset
open scoped Classical
namespace Bounty
section Rows
variable {S G I V K : Type} [Fintype S] [Fintype G] [DecidableEq G]
  [Fintype I] {Ps : S → Finset ℕ} {P : G → Type} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)] {J ell : ℕ} {M : G → ℕ}
  (shared : I → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : I → Type) [∀ i, Fintype (A i)]
  (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J → SharedActiveLabels P (shared i) → A i → G → ℤ)
  (kbig : ∀ _k : K, ∀ i, SharedActiveLabels P (shared i) → A i → ℤ)
  (ω : ∀ i, SharedActiveLabels P (shared i) → A i → ℝ)
  (μ : ∀ g, P g → ℝ) (qghost : V → ℝ) (ρ : ℝ) (Vb : G → ℝ)
  (Vs : S → ℝ) (qedge : K → ℝ)
  (phase : ∀ tag s, PhysicalMixedWordEvent (ell := ell) n shared B A Δ D tag s → ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_word_row_edge (k : K)
    (F : PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B → ℂ)
    (s : PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B) :
    physicalMixedWordRow n shared B A Δ D kbig ω μ qghost ρ Vb Vs qedge phase
      (some (.inr k)) F s =
    ∑ i : I, ∑ a : A i, (ω i (productActiveMemorySplit (shared i) B s.2).1 a : ℂ) *
      physicalSmallBigFullPhasedAction n (shared i) B
        (fun d c => Δ k i d c a) (fun d c => D k i d c a) μ ρ Vb
        (fun c => kbig k i c a) Vs (qedge k)
        (fun s e => phase (some (.inr k)) s ⟨i, a, e⟩) F s := by
  unfold physicalMixedWordRow finiteLocalPhasedRow
  change (∑ e : Σ i : I, Σ a : A i, _, _) = _
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_sigma]
  apply sum_congr rfl
  intro a _
  unfold physicalSmallBigFullPhasedAction physicalSmallBigPhasedAction
  rw [mul_sum]
  apply sum_congr rfl
  intro e _
  simp only [physicalMixedWordWeight, physicalMixedWordTarget, Complex.ofReal_mul]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_word_row_ghost (j : V)
    (F : PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B → ℂ)
    (s : PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B) :
    physicalMixedWordRow n shared B A Δ D kbig ω μ qghost ρ Vb Vs qedge phase
      (some (.inl j)) F s =
    ∑ e : CoupledGhostEvent M B s.2,
      (coupledGhostJointEventWeight
        (fun g => physicalGhostRetention (n g) (qghost j) ρ)
        (fun g => physicalGhostTermination (n g) (qghost j) ρ)
        (fun g => physicalGhostBirth (n g) (qghost j) ρ (Vb g))
        (fun g => unrestrictedResidueWeight (μ g)) M B s.2 e : ℂ) *
      phase (some (.inl j)) s e * F (s.1, coupledGhostJointEventTarget M B s.2 e) := rfl
end Rows
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Plans
variable {S I V K : Type} {Ps : S → Finset ℕ} {J ell : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def PhysicalMixedSmallPlan : List (Option (V ⊕ K)) → Type
  | [] => PUnit
  | none :: ks => PhysicalPermutations S J ell × PhysicalMixedSmallPlan ks
  | some (.inl _) :: ks => PhysicalMixedSmallPlan ks
  | some (.inr _) :: ks => (I × PhysicalMarkLists Ps J ell) × PhysicalMixedSmallPlan ks
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable abbrev physicalMixedSmallPlanFintype [Fintype S] [Fintype I] :
    ∀ ks, Fintype (PhysicalMixedSmallPlan (Ps := Ps) (J := J) (ell := ell) (I := I) (V := V) (K := K) ks)
  | [] => inferInstanceAs (Fintype PUnit)
  | none :: ks => let _ := physicalMixedSmallPlanFintype ks; inferInstanceAs (Fintype (_ × _))
  | some (.inl _) :: ks => physicalMixedSmallPlanFintype ks
  | some (.inr _) :: ks => let _ := physicalMixedSmallPlanFintype ks; inferInstanceAs (Fintype (_ × _))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PhysicalMixedBigKey := K × I × PhysicalMarkLists Ps J ell × PhysicalMarkLists Ps J ell
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalMixedBigSteps : ∀ ks : List (Option (V ⊕ K)), PhysicalMarkLists Ps J ell →
    PhysicalMixedSmallPlan (Ps := Ps) (J := J) (ell := ell) (I := I) ks → List (Option (V ⊕ PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K)))
  | [], _, _ => []
  | none :: ks, L, (σ, pl) => none :: physicalMixedBigSteps ks (physicalPermuteLabels σ L) pl
  | some (.inl j) :: ks, L, pl => some (.inl j) :: physicalMixedBigSteps ks L pl
  | some (.inr k) :: ks, L, ((i, R), pl) => some (.inr (k, i, L, R)) :: physicalMixedBigSteps ks R pl
end Plans
section Big
variable {S G I V K : Type} [Fintype S] [Fintype G] [DecidableEq G]
  {Ps : S → Finset ℕ} {P : G → Type} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : G → ℕ}
  (shared : I → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : I → Type)
  (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J → SharedActiveLabels P (shared i) → A i → G → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PhysicalMixedPlannedBigPath (ks : List (Option (V ⊕ K)))
    (L : PhysicalMarkLists Ps J ell) (pl : PhysicalMixedSmallPlan (Ps := Ps) (J := J) (ell := ell) (I := I) ks)
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B) :=
  FullPermutationMixedPath n
    (fun key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K) => shared key.2.1) B
    (fun key _ => A key.2.1)
    (fun key c a => Δ key.1 key.2.1 (physicalSharedPrefix key.2.2.1) c a)
    (fun key c a => D key.1 key.2.1 (physicalSharedPrefix key.2.2.1) c a)
    (physicalMixedBigSteps ks L pl) x
end Big
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Weight
variable {S G I V K : Type} [Fintype S] [Fintype G] [DecidableEq G]
  {Ps : S → Finset ℕ} {P : G → Type}
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : G → ℕ}
  (shared : I → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : I → Type)
  (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J → SharedActiveLabels P (shared i) → A i → G → ℤ)
  (kbig : ∀ _k : K, ∀ i, SharedActiveLabels P (shared i) → A i → ℤ)
  (Vs : S → ℝ) (qedge : K → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedSmallWeight (tag : Option (V ⊕ K))
    (s : PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B) :
    PhysicalMixedWordEvent n shared B A Δ D tag s → ℝ :=
  match tag with
  | none => fun _ => (Fintype.card (PhysicalPermutations S J ell) : ℝ)⁻¹
  | some (.inl _) => fun _ => 1
  | some (.inr k) => fun e =>
      if physicalSharedPrefix s.1.2 = physicalSharedPrefix e.2.2.1 then
        physicalCompletionMass Vs (fun _ => (∅ : Finset (Fin J))) ell *
        (physicalResidueVertexWeight s.1.2 (Real.sqrt (qedge k)) s.1.1 *
          physicalResidueVertexWeight e.2.2.1 (Real.sqrt (qedge k))
            (physicalTranslateResidues s.1.1
              (kbig k e.1 (productActiveMemorySplit (shared e.1) B s.2).1 e.2.1 *
                (physicalSharedProduct (physicalSharedPrefix s.1.2) : ℕ))))
      else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_word_edge_weight_factor
    (ω : ∀ i, SharedActiveLabels P (shared i) → A i → ℝ)
    (μ : ∀ g, P g → ℝ) (qghost : V → ℝ) (ρ : ℝ) (Vb : G → ℝ)
    (k : K) (s : PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B)
    (e : PhysicalMixedWordEdge n shared B A Δ D k s) :
    physicalMixedWordWeight n shared B A Δ D kbig ω μ qghost ρ Vb Vs qedge (some (.inr k)) s e =
      physicalMixedSmallWeight (V := V) n shared B A Δ D kbig Vs qedge (some (.inr k)) s e *
      fullActiveEdgeEventWeight n (shared e.1) B (fun _ => A e.1)
        (Δ k e.1 (physicalSharedPrefix s.1.2)) (D k e.1 (physicalSharedPrefix s.1.2))
        (ω e.1) μ ρ Vb s.2
        (fullActiveFixedAuxEvent n (shared e.1) B
          (Δ k e.1 (physicalSharedPrefix s.1.2)) (D k e.1 (physicalSharedPrefix s.1.2))
          s.2 e.2.1 e.2.2.2) := by
  simp only [physicalMixedWordWeight, physicalMixedSmallWeight, physicalSmallBigPositiveWeight,
    physicalSmallBigFullWeight, fullActiveEdgeEventWeight, fullActiveFixedAuxEvent, one_mul]
  split_ifs <;> ring
end Weight
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_finite_root_term_partial_unrestricted
    {I : Type*} {N J ell n : ℕ} {P : Fin N → Finset ℕ}
    [∀ a : PhysicalPrime P, NeZero a.2.val]
    (groups : Finset (Fin N)) (V : Fin N → ℝ) (patterns : Finset I)
    (C : I → Fin N → Finset (Fin J)) (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
      PhysicalAuxLabels P (C i) → ℂ)
    (L : PhysicalMarkLists P J ell)
    (p : Fin (n + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell)
    (hV : ∀ g, 0 < V g)
    (hP : ∀ g a, a ∈ P g → Nat.Prime a)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (hk : ∀ j : Fin (n + 1), ∀ g s,
      ¬ (((physicalPathSelectedEquiv patterns C (L, p)).2.2.1 j.castSucc g s).val : ℤ) ∣
        physicalPathSelectedMultiplier C k p j)
    (b : PhysicalPrime P → ℝ)
    (hb : ∀ a : PhysicalPrime P, a.1 ∈ groups →
      b a = 1 - (∑ j ∈ range (n + 2), (1 - physicalEndpointSchedule q (n + 1) j)) / a.2.val)
    (hb0 : ∀ a : PhysicalPrime P, a.1 ∈ groups → b a ≠ 0) :
    (physicalStateMass V J ell : ℂ) * physicalFiniteReturnScalar V patterns C ζ k K n L p *
      (physicalFiniteVertexExpectation C q k n L p : ℂ) =
    if physicalBareOffset C k (finitePathLabels p) (finitePathMarks L p) (n + 1) (n + 1) = 0 then
      (physicalGroupPathMass V groupsᶜ
        (fun j => C (finitePathLabels p j).2.2.1.val) ell (n + 1) : ℂ) *
        physicalMemoryWalkScalar V patterns C ζ K (finitePathLabels p) (finitePathMarks L p) (n + 1) *
        (poolPathResidueExpectation (fun a : PhysicalPrime P => a.2.val)
          (physicalPrimeGroups P groupsᶜ) (range (n + 2))
          (fun a => (range (n + 2)).filter (fun j => a ∈ physicalMarkedPrimes (finitePathMarks L p j)))
          (fun a j => -(physicalBareOffset C k (finitePathLabels p) (finitePathMarks L p)
            (n + 1) j : ZMod a.2.val))
          (fun j => 1 - physicalEndpointSchedule q (n + 1) j) : ℝ) *
        (∏ a ∈ physicalPrimeGroups P groups, b a : ℝ) *
        (∏ a ∈ physicalPrimeGroups P groups,
          ghostPhaseRunHistory (fun j => decide (a ∈ physicalMarkedPrimes (finitePathMarks L p j)))
            (fun j => -(physicalBareOffset C k (finitePathLabels p) (finitePathMarks L p)
              (n + 1) j : ZMod a.2.val))
            (fun j => 1 - physicalEndpointSchedule q (n + 1) j)
            ((a.2.val : ℝ) * b a)⁻¹ (V a.1) (n + 1) : ℝ)
    else 0 := by
  by_cases ho : physicalBareOffset C k (finitePathLabels p) (finitePathMarks L p) (n + 1) (n + 1) = 0
  · rw [if_pos ho]
    by_cases hs : physicalFiniteReturnScalar V patterns C ζ k K n L p = 0
    · have hbare : physicalBareWalkScalar V patterns C ζ K
          (finitePathLabels p) (finitePathMarks L p) (n + 1) = 0 := by
        simpa only [physicalFiniteReturnScalar, physicalBareReturnScalar, if_pos ho] using hs
      have hmem := (physical_memory_walk_scalar_zero_iff V hV patterns C ζ K
        (finitePathLabels p) (finitePathMarks L p) (n + 1)).mpr hbare
      simp only [hs, hmem, mul_zero, zero_mul]
    · by_cases hc : ∃ r : PhysicalResidues P, physicalFinitePathResidueCompatible C k n r L p
      · exact physical_finite_root_term_partial_memory_normalization groups V patterns C q ζ k K L p
          ⟨hs, hc⟩ hP hdis hk b hb hb0
      · have he := physical_finite_vertex_expectation_zero_of_incompatible hdis hP C q k n L p hc
        have hz := physical_partial_run_residue_zero groups V (finitePathMarks L p) (n + 1)
          (fun a j => -(physicalBareOffset C k (finitePathLabels p) (finitePathMarks L p)
            (n + 1) j : ZMod a.2.val)) (fun j => 1 - physicalEndpointSchedule q (n + 1) j)
          b hb hb0 he
        have hzc := congrArg (fun z : ℝ => (z : ℂ)) hz
        push_cast at hzc
        rw [he]
        simp only [Complex.ofReal_zero, mul_zero]
        push_cast
        linear_combination -(physicalGroupPathMass V groupsᶜ
          (fun j => C (finitePathLabels p j).2.2.1.val) ell (n + 1) : ℂ) *
          physicalMemoryWalkScalar V patterns C ζ K (finitePathLabels p) (finitePathMarks L p) (n + 1) *
          (∏ a ∈ physicalPrimeGroups P groups, (b a : ℂ)) * hzc
  · simp only [physicalFiniteReturnScalar, physicalBareReturnScalar, if_neg ho, mul_zero, zero_mul]
end Bounty
end
section
open Finset MeasureTheory Filter
namespace Bounty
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
    (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B steps)))
end Owner
end Bounty
end
section
open Filter Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_harmonic_energy_polynomial {c A : ℝ}
    (hc : 0 < c) (hA : 0 ≤ A) :
    ∀ᶠ L : ℝ in atTop, ∀ (G : Type*) [Fintype G]
      (ι : G → candidatePIndices c L) (J : ℕ) (C : G → Finset (Fin J))
      (aux : PhysicalAuxLabels (fun g => candidatePBand (c*L) (ι g).val) C),
      (J*Fintype.card G : ℕ) ≤ A*Real.log L →
      ∀ Z : ℝ, 0 < Z → 1 ≤ Z*(physicalFreeFactor C aux : ℝ) →
      3*Z < Real.exp (4*L) →
      2*((⌈3*Z*(physicalFreeFactor C aux : ℝ)⌉₊ : ℝ)/(Z*(physicalFreeFactor C aux : ℝ)/2))*
        (1+Real.log (⌈3*Z*(physicalFreeFactor C aux : ℝ)⌉₊ : ℝ))^15 ≤ L^(31 : ℝ) := by
  obtain ⟨v, V, _, _, hpool⟩ := exists_candidate_P_pool_bounds hc
  filter_upwards [hpool, eventually_physical_harmonic_energy_polynomial hA
    (by norm_num : (0 : ℝ) ≤ 2/5)] with L hp he
  intro G _ ι J C aux hslots Z hZ hprod hcut
  have hprime : ∀ g p, p ∈ candidatePBand (c*L) (ι g).val → p.Prime := by
    intro g p hpg
    exact ((hp.2.2.2.2.2 (ι g).val (ι g).property).2.2 p hpg).1
  have hplog : ∀ g p, p ∈ candidatePBand (c*L) (ι g).val → Real.log (p : ℝ) ≤ L^(2/5 : ℝ) := by
    intro g p hpg
    apply (Real.log_le_iff_le_exp (by exact_mod_cast (hprime g p hpg).pos)).mpr
    exact ((hp.2.2.2.2.2 (ι g).val (ι g).property).2.2 p hpg).2.2
  have hexp : (15*(max 1 (2/5 : ℝ)+1)+1) = (31 : ℝ) := by norm_num
  simpa only [hexp] using he G (fun g => candidatePBand (c*L) (ι g).val) J C aux
    hprime hplog hslots Z hZ hprod hcut
end Bounty
end
section
open Filter Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_physical_free_factor_subexponential {A s ε : ℝ}
    (hA : 0 ≤ A) (hs : s < 1) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (G : Type*) [Fintype G] (P : G → Finset ℕ)
      (J : ℕ) (C : G → Finset (Fin J)) (aux : PhysicalAuxLabels P C),
      (∀ g p, p ∈ P g → (p : ℝ) ≤ Real.exp (L^s)) →
      (J*Fintype.card G : ℕ) ≤ A*Real.log L →
      (physicalFreeFactor C aux : ℝ) ≤ Real.exp (ε*L) := by
  filter_upwards [eventually_scaled_log_sublinear hA hs hε,
    eventually_ge_atTop (0 : ℝ)] with L hb hL
  intro G _ P J C aux hp hslots
  apply (physical_free_factor_exp_bound C aux (Real.rpow_nonneg hL s) hp).trans
  apply Real.exp_le_exp.mpr
  have hslot : L^s*((J*Fintype.card G : ℕ) : ℝ) ≤ A*L^s*Real.log L := by
    simpa only [mul_assoc, mul_left_comm] using
      mul_le_mul_of_nonneg_left hslots (Real.rpow_nonneg hL s)
  exact hslot.trans hb
end Bounty
end
section
open Filter Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_physical_harmonic_log_linear {A s ε : ℝ}
    (hA : 0 ≤ A) (hs : s < 1) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (G : Type*) [Fintype G] (P : G → Finset ℕ)
      (J : ℕ) (C : G → Finset (Fin J)) (aux : PhysicalAuxLabels P C),
      (∀ g p, p ∈ P g → p.Prime) →
      (∀ g p, p ∈ P g → (p : ℝ) ≤ Real.exp (L^s)) →
      (J*Fintype.card G : ℕ) ≤ A*Real.log L →
      ∀ Z : ℝ, 0 < Z → 1 ≤ Z*(physicalFreeFactor C aux : ℝ) →
      3*Z < Real.exp (4*L) →
      Real.log (⌈3*Z*(physicalFreeFactor C aux : ℝ)⌉₊ : ℝ) ≤ (4+ε)*L := by
  filter_upwards [eventually_scaled_log_sublinear hA hs (half_pos hε),
    eventually_ge_atTop (2*Real.log 4/ε), eventually_ge_atTop (0 : ℝ)] with L hb hc hL
  intro G _ P J C aux hprime hp hslots Z hZ hprod hcut
  have hlog := physical_harmonic_log_bound_of_original_cutoff C aux hprime
    (Real.rpow_nonneg hL s) hZ hp hprod hcut
  have hslot : L^s*((J*Fintype.card G : ℕ) : ℝ) ≤ A*L^s*Real.log L := by
    simpa only [mul_assoc, mul_left_comm] using
      mul_le_mul_of_nonneg_left hslots (Real.rpow_nonneg hL s)
  have hconst : 2*Real.log 4 ≤ L*ε := (div_le_iff₀ hε).mp hc
  nlinarith
end Bounty
end
section
open Filter Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_typeII_harmonic_scale_lower {b K : ℝ}
    (hb : 0 < b) (hK : 0 ≤ K) :
    ∀ᶠ L : ℝ in atTop, ∀ U V : ℝ,
      exp (b*L) ≤ U → exp (b*L) ≤ V → ∀ j : ℕ,
      2*exp (b*L) ≤ typeIISmoothDyadicScale U V (U*L^(-K)) j := by
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop (log 32/b)] with L hL hc
  intro U V hUlo hVlo j
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  have hU : 0 < U := (exp_pos _).trans_le hUlo
  have hV : 0 < V := (exp_pos _).trans_le hVlo
  have hE : 0 < U*L^(-K) := mul_pos hU (rpow_pos_of_pos hL0 _)
  have h32 : (32 : ℝ) ≤ exp (b*L) := by
    have hh : log 32 ≤ b*L := by nlinarith [(div_le_iff₀ hb).mp hc]
    calc
      _ = exp (log 32) := (exp_log (by norm_num)).symm
      _ ≤ _ := exp_le_exp.mpr hh
  have hUV : exp (b*L)*exp (b*L) ≤ U*V :=
    mul_le_mul hUlo hVlo (exp_pos _).le hU.le
  have hpow : 1 ≤ L^K := one_le_rpow hL hK
  have heq : typeIISmoothDyadicScale U V (U*L^(-K)) 0 = U*V*L^K/16 := by
    simp only [typeIISmoothDyadicScale, pow_zero, mul_one]
    rw [rpow_neg hL0.le]
    field_simp
  calc
    _ ≤ U*V/16 := by nlinarith [mul_le_mul_of_nonneg_right h32 (exp_pos (b*L)).le]
    _ ≤ U*V*L^K/16 := by nlinarith [mul_le_mul_of_nonneg_left hpow (mul_pos hU hV).le]
    _ = typeIISmoothDyadicScale U V (U*L^(-K)) 0 := heq.symm
    _ ≤ _ := typeII_smooth_dyadic_scale_mono_zero hU hV hE j
end Bounty
end
section
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem selected_marked_phased_pair {G : Type*} [Fintype G]
    (P : G → Finset ℕ) (marks : G → ℕ) (f g : GroupMarkedLists P marks → ℂ)
    (w z : ℕ) (Ww Wz a b : ℝ) (C θ F H K : ℂ)
    (hpair : K = C*physicalPhase a w*physicalPhase b z*
      ((Ww : ℂ)*groupMarkedAverage P marks (w : ℤ) f)*
      ((Wz : ℂ)*groupMarkedAverage P marks (z : ℤ) g)) :
    θ*star F*H*K = C*θ*
      star (physicalPhase (-a) w*((Ww : ℂ)*groupMarkedAverage P marks (w : ℤ) (fun u => star (f u))*F))*
      (physicalPhase b z*((Wz : ℂ)*groupMarkedAverage P marks (z : ℤ) g*H)) := by
  have hs := real_weighted_marked_source_conjugation P marks (w : ℤ) f Ww F
  rw [hpair, star_mul, hs, physical_phase_star, neg_neg]
  ring
end Bounty
end
section
open Finset Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_coefficient_mass_le (S : Finset ℤ) (θ f g : ℤ → ℂ)
    {Y : ℝ} (hY : 0 < Y) (hYn : ∀ n ∈ S, Y ≤ (n : ℝ))
    (hθ : ∀ n ∈ S, ‖θ n‖ ≤ 1) :
    (∑ n ∈ S, ‖(θ n/(n : ℂ))*star (f n)*g n‖) ≤
      (1/Y)*sqrt (∑ n ∈ S, ‖f n‖^2)*sqrt (∑ n ∈ S, ‖g n‖^2) := by
  have hterm (n : ℤ) (hn : n ∈ S) : ‖θ n/(n : ℂ)‖ ≤ 1/Y := by
    have hn0 : (0 : ℝ) < n := hY.trans_le (hYn n hn)
    have hnorm : ‖(n : ℂ)‖ = (n : ℝ) := by
      rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hn0]
    rw [norm_div, hnorm]
    exact div_le_div₀ (by norm_num) (hθ n hn) hY (hYn n hn)
  calc
    _ ≤ ∑ n ∈ S, (1/Y)*(‖f n‖*‖g n‖) := by
      apply sum_le_sum
      intro n hn
      rw [norm_mul, norm_mul, norm_star]
      exact (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right (hterm n hn) (norm_nonneg _)) (norm_nonneg _)).trans_eq (by ring)
    _ = (1/Y)*∑ n ∈ S, ‖f n‖*‖g n‖ := (mul_sum ..).symm
    _ ≤ _ := by
      simpa only [mul_assoc] using mul_le_mul_of_nonneg_left
        (Real.sum_mul_le_sqrt_mul_sqrt S (fun n => ‖f n‖) (fun n => ‖g n‖))
        (one_div_nonneg.mpr hY.le)
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mellin_phased_source_conj (X Z v a : ℝ) (F : ℤ → ℂ) (n : ℤ) :
    star (physicalMellinSource X Z v (fun m => physicalPhase (-a) m.natAbs * F m) n) =
      (X : ℂ) * (n : ℂ)⁻¹ * physicalMellinPhase v ((n : ℝ) / Z) *
        (physicalPhase a n.natAbs * star (F n)) := by
  simp only [physicalMellinSource, star_mul, Complex.star_def,
    Complex.conj_ofReal, physical_mellin_phase_conj, physical_phase_star, neg_neg]
  push_cast
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mellin_phased_source_norm (X Z v a : ℝ) (F : ℤ → ℂ) (n : ℤ) :
    ‖physicalMellinSource X Z v (fun m => physicalPhase (-a) m.natAbs * F m) n‖ =
      |X / (n : ℝ)| * ‖F n‖ := by
  simp only [physicalMellinSource, norm_mul, physical_mellin_phase_norm,
    physical_phase_norm, mul_one, one_mul, Complex.norm_real, Real.norm_eq_abs]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mellin_phased_edge_normalized (X Z a b v : ℝ)
    (d : ℕ) (n z : ℤ) (F G : ℤ → ℂ)
    (hX : X ≠ 0) (hZ : Z ≠ 0) (hd : d ≠ 0) (hn : n ≠ 0) :
    (X : ℂ)⁻¹ * physicalPhase (-(a+b+v)) d *
        star (physicalMellinSource X Z v (fun m => physicalPhase (-a) m.natAbs * F m) n) *
        (physicalPhase b z.natAbs * G z) =
      physicalPhase (-(a+b)) d * physicalMellinPhase v ((n : ℝ) / (Z * d)) *
        ((n : ℂ)⁻¹ * physicalPhase a n.natAbs * physicalPhase b z.natAbs * star (F n) * G z) := by
  have hXc : (X : ℂ) ≠ 0 := by exact_mod_cast hX
  have hnr : (n : ℝ) ≠ 0 := by exact_mod_cast hn
  rw [physical_mellin_phased_source_conj]
  rw [show -(a+b+v) = -(a+b) + (-v) by ring, physical_phase_add]
  calc
    _ = ((X : ℂ)⁻¹ * (X : ℂ)) * physicalPhase (-(a+b)) d *
        (physicalMellinPhase v ((n : ℝ) / Z) * physicalPhase (-v) d) *
        ((n : ℂ)⁻¹ * physicalPhase a n.natAbs * physicalPhase b z.natAbs * star (F n) * G z) := by
      ring
    _ = _ := by
      rw [inv_mul_cancel₀ hXc, one_mul, physical_mellin_phase_ratio v (n : ℝ) Z d hnr hZ hd]
end Bounty
end
section
open Finset Filter
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_subset_product_range {c ε : ℝ}
    (hc : 0 < c) (hε : 0 < ε) (J : ℕ) :
    ∀ᶠ L : ℝ in atTop, ∀ (S : Finset ℕ), S ⊆ candidatePIndices c L →
      ∀ (ell : ℕ) (probes : S → Finset (Fin J)) (r : Finset S)
        (A : Finset (RepeatedBigFlatIndex S J ell)),
        A ⊆ r.sigma (repeatedBigPrimeProbeSlots probes) → A.Nonempty →
        ∀ a : (∀ i : A, candidatePBand (c*L) i.val.1.val),
          Real.exp (L^(1/10 : ℝ)) ≤ (∏ i, (a i).val : ℕ) ∧
          (∏ i, (a i).val : ℕ) ≤ Real.exp (ε*L) := by
  obtain ⟨v, W, _, _, hpool⟩ := exists_candidate_P_pool_bounds hc
  let D : ℝ := (J : ℝ)*(2/(5*Real.log 2))
  filter_upwards [hpool, eventually_scaled_log_sublinear
    (A := D) (by dsimp [D]; positivity) (s := (2/5 : ℝ)) (by norm_num) hε]
    with L hp hscaled
  intro S hS ell probes r A hA hne a
  have hdata (i : A) := (hp.2.2.2.2.2 i.val.1.val (hS i.val.1.property)).2.2
    (a i).val (a i).property
  have hcard : (A.card : ℝ) ≤ D*Real.log L := by
    have hAcard : A.card ≤ J*S.card :=
      (card_le_card hA).trans ((repeated_big_prime_probe_sigma_card_le
        probes r (fun g => by simpa using card_le_univ (probes g))).trans
        (Nat.mul_le_mul_left J (by simpa only [Fintype.card_coe] using card_le_univ r)))
    have hScard : (S.card : ℝ) ≤ (2/(5*Real.log 2))*Real.log L :=
      (Nat.cast_le.mpr (card_le_card hS)).trans hp.2.2.2.1
    calc
      _ ≤ (J : ℝ)*S.card := by exact_mod_cast hAcard
      _ ≤ (J : ℝ)*((2/(5*Real.log 2))*Real.log L) :=
        mul_le_mul_of_nonneg_left hScard (Nat.cast_nonneg J)
      _ = _ := by dsimp [D]; ring
  constructor
  · obtain ⟨i, hi⟩ := hne
    have hsingle : (a ⟨i, hi⟩).val ≤ ∏ j : A, (a j).val :=
      single_le_prod' (fun j _ => (hdata j).1.one_le) (mem_univ (⟨i, hi⟩ : A))
    exact (hdata ⟨i, hi⟩).2.1.le.trans (by exact_mod_cast hsingle)
  · calc
      ((∏ i, (a i).val : ℕ) : ℝ) = ∏ i : A, ((a i).val : ℝ) := by simp only [Nat.cast_prod]
      _ ≤ ∏ _i : A, Real.exp (L^(2/5 : ℝ)) :=
        prod_le_prod₀ (fun _ _ => Nat.cast_nonneg _) (fun i _ => (hdata i).2.2)
      _ = Real.exp ((A.card : ℝ)*L^(2/5 : ℝ)) := by
        rw [← Real.exp_sum]
        simp only [sum_const, card_univ, Fintype.card_coe, nsmul_eq_mul]
      _ ≤ Real.exp (D*L^(2/5 : ℝ)*Real.log L) := Real.exp_le_exp.mpr (by
        have hh := mul_le_mul_of_nonneg_right hcard (Real.rpow_nonneg (zero_le_one.trans hp.1) (2/5))
        nlinarith)
      _ ≤ Real.exp (ε*L) := Real.exp_le_exp.mpr hscaled
end Bounty
end
section
open Finset MeasureTheory
namespace Bounty
end Bounty
end
section
open Finset MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem box_weight_eq_phase_div (s x : ℝ) :
    harmonicMellinWeight s x = physicalMellinPhase s x / (x : ℂ) := by
  unfold harmonicMellinWeight physicalMellinPhase
  rw [mul_comm Complex.I]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem normalized_box_phase_ratio {Y x : ℝ} (hY : 0 < Y) (hx : 0 < x)
    (s u : ℝ) :
    physicalMellinPhase s x * physicalMellinPhase (2 * Real.pi * u) (x / Y) =
      physicalMellinPhase (-2 * Real.pi * u) Y *
        physicalMellinPhase (s + 2 * Real.pi * u) x := by
  unfold physicalMellinPhase
  rw [Real.log_div hx.ne' hY.ne']
  simp only [← Complex.exp_add]
  congr 1
  push_cast
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem normalized_box_weight_ratio {Y x : ℝ} (hY : 0 < Y) (hx : 0 < x)
    (s u : ℝ) :
    harmonicMellinWeight s x * physicalMellinPhase (2 * Real.pi * u) (x / Y) =
      physicalMellinPhase (-2 * Real.pi * u) Y *
        harmonicMellinWeight (s + 2 * Real.pi * u) x := by
  simp only [box_weight_eq_phase_div]
  calc
    _ = (physicalMellinPhase s x *
        physicalMellinPhase (2 * Real.pi * u) (x / Y)) / (x : ℂ) := by ring
    _ = _ := by rw [normalized_box_phase_ratio hY hx]; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_normalized_four_box_integrable (Y s : ℝ) (D A B C : Finset ℕ)
    (δ α β γ : ℕ → ℂ)
    (hD : ∀ d ∈ D, 0 < d) (hA : ∀ a ∈ A, 0 < a)
    (hB : ∀ b ∈ B, 0 < b) (hC : ∀ c ∈ C, 0 < c) :
    Integrable (fun u : ℝ => harmonicWindowLogFourier u *
      physicalMellinPhase (-2 * Real.pi * u) Y *
        ((∑ d ∈ D, δ d * harmonicMellinWeight (s + 2 * Real.pi * u) d) *
          (∑ a ∈ A, α a * harmonicMellinWeight (s + 2 * Real.pi * u) a) *
          (∑ b ∈ B, β b * harmonicMellinWeight (s + 2 * Real.pi * u) b) *
          (∑ c ∈ C, γ c * harmonicMellinWeight (s + 2 * Real.pi * u) c))) := by
  have hi := finite_mellin_sum_integrable (D ×ˢ (A ×ˢ (B ×ˢ C)))
    (fun u => harmonicWindowLogFourier u * physicalMellinPhase (-2 * Real.pi * u) Y)
    (fun u => s + 2 * Real.pi * u)
    (physical_mellin_phase_integrable harmonicWindowLogFourier
      (fun u => -2 * Real.pi * u) harmonic_window_log_fourier_integrable (by fun_prop) Y)
    (by fun_prop)
    (fun q => (δ q.1 * α q.2.1 * β q.2.2.1 * γ q.2.2.2) /
      (((q.1*q.2.1*q.2.2.1*q.2.2.2 : ℕ) : ℝ) : ℂ))
    (fun q => ((q.1*q.2.1*q.2.2.1*q.2.2.2 : ℕ) : ℝ))
  apply hi.congr
  filter_upwards [] with u
  simp only [sum_product]
  rw [← harmonic_mellin_four_factor_box D A B C hD hA hB hC δ α β γ]
  congr 1
  apply sum_congr rfl
  intro d _
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  apply sum_congr rfl
  intro c _
  rw [box_weight_eq_phase_div]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_normalized_four_box_mellin {Y : ℝ} (hY : 0 < Y) (s : ℝ)
    (D A B C : Finset ℕ) (δ α β γ : ℕ → ℂ)
    (hD : ∀ d ∈ D, 0 < d) (hA : ∀ a ∈ A, 0 < a)
    (hB : ∀ b ∈ B, 0 < b) (hC : ∀ c ∈ C, 0 < c) :
    (∑ d ∈ D, ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C,
      (δ d * α a * β b * γ c) *
        ((harmonicCommonCutoff (((d*a*b*c : ℕ) : ℝ) / Y) /
          ((d*a*b*c : ℕ) : ℝ) : ℝ) : ℂ) *
        physicalMellinPhase s ((d*a*b*c : ℕ) : ℝ)) =
      ∫ u : ℝ, harmonicWindowLogFourier u * physicalMellinPhase (-2 * Real.pi * u) Y *
        ((∑ d ∈ D, δ d * harmonicMellinWeight (s + 2 * Real.pi * u) d) *
          (∑ a ∈ A, α a * harmonicMellinWeight (s + 2 * Real.pi * u) a) *
          (∑ b ∈ B, β b * harmonicMellinWeight (s + 2 * Real.pi * u) b) *
          (∑ c ∈ C, γ c * harmonicMellinWeight (s + 2 * Real.pi * u) c)) := by
  let K := D ×ˢ (A ×ˢ (B ×ˢ C))
  let m : ℕ × ℕ × ℕ × ℕ → ℝ := fun q => ((q.1*q.2.1*q.2.2.1*q.2.2.2 : ℕ) : ℝ)
  let f : ℕ × ℕ × ℕ × ℕ → ℂ := fun q => δ q.1 * α q.2.1 * β q.2.2.1 * γ q.2.2.2
  have hm : ∀ q ∈ K, 0 < m q := by
    intro q hq
    obtain ⟨hd, ha, hb, hc⟩ := by simpa only [K, mem_product] using hq
    dsimp only [m]
    exact_mod_cast mul_pos (mul_pos (mul_pos (hD q.1 hd) (hA q.2.1 ha))
      (hB q.2.2.1 hb)) (hC q.2.2.2 hc)
  have hrep := finite_mellin_sum_representation K harmonicWindowLogFourier
    (fun u => 2 * Real.pi * u) harmonic_window_log_fourier_integrable (by fun_prop)
    (fun q => f q * harmonicMellinWeight s (m q)) (fun q => m q / Y)
    (fun x => (harmonicCommonCutoff x : ℂ)) (by
      intro q hq _
      exact harmonic_window_cutoff_mellin_representation (div_pos (hm q hq) hY))
  calc
    _ = ∑ q ∈ K, (f q * harmonicMellinWeight s (m q)) *
        (harmonicCommonCutoff (m q / Y) : ℂ) := by
      dsimp only [K, f, m]
      simp only [sum_product]
      apply sum_congr rfl
      intro d _
      apply sum_congr rfl
      intro a _
      apply sum_congr rfl
      intro b _
      apply sum_congr rfl
      intro c _
      rw [box_weight_eq_phase_div, Complex.ofReal_div]
      ring
    _ = ∫ u : ℝ, harmonicWindowLogFourier u * ∑ q ∈ K,
        (f q * harmonicMellinWeight s (m q)) *
          physicalMellinPhase (2 * Real.pi * u) (m q / Y) := hrep
    _ = _ := by
      apply integral_congr_ae
      filter_upwards [] with u
      have hs : (∑ q ∈ K, (f q * harmonicMellinWeight s (m q)) *
          physicalMellinPhase (2 * Real.pi * u) (m q / Y)) =
        physicalMellinPhase (-2 * Real.pi * u) Y *
          ∑ q ∈ K, f q * harmonicMellinWeight (s + 2 * Real.pi * u) (m q) := by
        rw [mul_sum]
        apply sum_congr rfl
        intro q hq
        rw [mul_assoc, normalized_box_weight_ratio hY (hm q hq)]
        ring
      rw [hs, ← mul_assoc]
      dsimp only [K, f, m]
      simp only [sum_product]
      rw [harmonic_mellin_four_factor_box D A B C hD hA hB hC δ α β γ]
end Bounty
end
section
open Finset MeasureTheory
namespace Bounty
end Bounty
end
section
open Finset MeasureTheory Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_common_centered_fourier_of_mellin {b : ℝ} (hb : 0 < b)
    (A B : ℝ) :
    ∃ D : ℝ, A < D ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (Y H c : ℝ) (f : ℤ → ℂ),
      Real.exp (b*L) ≤ Y → Real.log Y ≤ 6*L →
      1 ≤ H → H ≤ Real.exp ((b/2)*L) →
      (∑ n ∈ harmonicCommonSupport Y, ‖f n‖^2) ≤ Y*L^B →
      (∫ t in {t : ℝ | |t| ≤ L*Y/H},
        ‖localMellinPolynomial ((harmonicCommonSupport Y).image Int.natAbs)
          (fun n => f n*fourier (n:ℤ) (c:AddCircle (1:ℝ))) t‖^2) ≤ Y^2*L^(-D) →
      (∫ x in Set.Icc (c-1/H) (c+1/H),
        ‖finiteFourierSum (harmonicCommonSupport Y) f x‖^2) ≤ Y*L^(-A) := by
  obtain ⟨D,hD,hred⟩ := eventually_local_fourier_of_mellin hb (by norm_num : (0:ℝ)≤64) A B
  refine ⟨D,hD,?_⟩
  filter_upwards [hred,eventually_harmonic_common_cutoff_geometry,
    eventually_ge_atTop (1:ℝ)] with L hred hcut hL
  intro Y H c f hY hlog hH hHu hE hM
  have hYp : 0 < Y := (Real.exp_pos _).trans_le hY
  have hY1 : 1 ≤ Y := (Real.one_le_exp (by positivity : 0 ≤ b*L)).trans hY
  have hHp : 0 < H := lt_of_lt_of_le zero_lt_one hH
  have hpos : ∀ n ∈ harmonicCommonSupport Y, 0 ≤ n :=
    fun n hn => (harmonic_common_support_positive hYp hn).le
  obtain ⟨hN,hlogN⟩ := hcut Y hY1 hlog
  have hSN : ∀ n ∈ (harmonicCommonSupport Y).image Int.natAbs,
      n ≤ ⌈4*Real.exp 2*Y⌉₊ :=
    fun n hn => (harmonic_common_natural_support_bound hYp hn).2
  have hS : ∀ n ∈ (harmonicCommonSupport Y).image Int.natAbs,
      Y/8 ≤ (n:ℝ) ∧ (n:ℝ) ≤ 64*Y := by
    intro n hn
    exact ⟨((mem_harmonic_common_natural_support hYp).mp hn).1,
      (Nat.cast_le.mpr (hSN n hn)).trans hN⟩
  rw [finite_fourier_centered_energy (harmonicCommonSupport Y) f hpos c H hHp]
  apply hred Y H ((harmonicCommonSupport Y).image Int.natAbs)
    (fun n => f n*fourier (n:ℤ) (c:AddCircle (1:ℝ))) ⌈4*Real.exp 2*Y⌉₊
    hY hH hHu hS hSN hN hlogN _ hM
  rw [finite_fourier_modulated_energy (harmonicCommonSupport Y) f hpos c]
  exact hE
end Bounty
end
section
open Filter MeasureTheory Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_schwartz_squared_tail_polynomial (f : SchwartzMap ℝ ℂ)
    {r : ℝ} (hr : 0 < r) (K E F : ℝ) (hK : 0 ≤ K) :
    ∀ᶠ L : ℝ in atTop,
      (∫ u in {u : ℝ | L^r < ‖u‖}, ‖f u‖)^2 * (K*L^E) ≤ L^(-F) := by
  filter_upwards [eventually_schwartz_tail_polynomial f hr 1 0 0 (by norm_num),
    eventually_schwartz_tail_polynomial f hr K E F hK,
    eventually_gt_atTop (0 : ℝ)] with L hsmall hdecay hL
  have ht0 : 0 ≤ ∫ u in {u : ℝ | L^r < ‖u‖}, ‖f u‖ :=
    integral_nonneg (fun _ => norm_nonneg _)
  have ht1 : (∫ u in {u : ℝ | L^r < ‖u‖}, ‖f u‖) ≤ 1 := by
    simpa only [rpow_zero, neg_zero, one_mul, mul_one] using hsmall
  calc
    _ ≤ (∫ u in {u : ℝ | L^r < ‖u‖}, ‖f u‖) * (K*L^E) :=
      mul_le_mul_of_nonneg_right (by nlinarith only [ht0,ht1])
        (mul_nonneg hK (rpow_nonneg hL.le E))
    _ ≤ L^(-F) := by simpa only [mul_assoc] using hdecay
end Bounty
end
section
open Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_rpow_le_exp_linear (K : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, L^K ≤ Real.exp (ε*L) := by
  filter_upwards [eventually_scaled_log_sublinear (A := max K 0)
    (le_max_right _ _) (s := 0) (by norm_num) hε,
    eventually_ge_atTop (1 : ℝ)] with L hscale hL
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  simp only [Real.rpow_zero, mul_one] at hscale
  rw [Real.rpow_def_of_pos hL0]
  apply Real.exp_le_exp.mpr
  calc
    Real.log L*K = K*Real.log L := mul_comm _ _
    _ ≤ max K 0*Real.log L :=
      mul_le_mul_of_nonneg_right (le_max_left _ _) (Real.log_nonneg hL)
    _ ≤ ε*L := hscale
end Bounty
end
section
open Finset Filter MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_harmonic_four_dyadic_energy {Ω : Type*} [MeasurableSpace Ω] :
    ∀ᶠ L : ℝ in atTop, ∀ (μ : Measure Ω) (Y : ℝ), 1 ≤ Y → Real.log Y ≤ 6*L →
      ∀ (δ α β γ : ℕ → ℂ) (phase : Ω → ℕ → ℂ) (E : ℝ), 0 ≤ E →
      let S := (harmonicCommonSupport Y).image Int.natAbs
      let N := ⌈4*Real.exp 2*Y⌉₊
      let F := fun s (n : ℕ) => (harmonicCommonCutoff ((n : ℝ)/Y) : ℂ) / (n : ℂ) * phase s n
      (∀ i ∈ dyadicNatIndices (Icc 1 N), ∀ j ∈ dyadicNatIndices (Icc 1 N),
        ∀ k ∈ dyadicNatIndices (Icc 1 N), ∀ l ∈ dyadicNatIndices (Icc 1 N),
        retainedFourDyadicBox S N i j k l →
        Integrable (fun s => ‖fourDyadicBoxSum N δ α β γ (F s) i j k l‖ ^ 2) μ) →
      (∀ i ∈ dyadicNatIndices (Icc 1 N), ∀ j ∈ dyadicNatIndices (Icc 1 N),
        ∀ k ∈ dyadicNatIndices (Icc 1 N), ∀ l ∈ dyadicNatIndices (Icc 1 N),
        retainedFourDyadicBox S N i j k l →
        (∫ s, ‖fourDyadicBoxSum N δ α β γ (F s) i j k l‖ ^ 2 ∂μ) ≤ E) →
      (∫ s, ‖∑ n ∈ S, endpointFourConvolution δ α β γ n * F s n‖ ^ 2 ∂μ) ≤ L ^ 9 * E := by
  filter_upwards [eventually_dyadic_eighth_card_le 64,
    eventually_harmonic_common_cutoff_geometry] with L hcard hgeom
  intro μ Y hY hlog δ α β γ phase E hE0 S N F hf hE
  have hY0 : 0 < Y := by linarith
  have hS : ∀ n ∈ S, n ≤ N := fun n hn =>
    (harmonic_common_natural_support_bound hY0 hn).2
  have hF : ∀ s n, n ∉ S → F s n = 0 := by
    intro s n hn
    dsimp only [F]
    rw [harmonic_common_cutoff_zero_outside_natural hY0 hn, Complex.ofReal_zero, zero_div, zero_mul]
  exact (endpoint_four_dyadic_energy μ S N hS δ α β γ F hF E hE0 hf hE).trans
    (mul_le_mul_of_nonneg_right (hcard N (hgeom Y hY hlog).2) hE0)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem retained_harmonic_four_dyadic_product_bounds {Y : ℝ} (hY : 0 < Y)
    {N i j k l d a b c : ℕ}
    (hbox : retainedFourDyadicBox ((harmonicCommonSupport Y).image Int.natAbs) N i j k l)
    (hd : d ∈ dyadicNatBucket (Icc 1 N) i) (ha : a ∈ dyadicNatBucket (Icc 1 N) j)
    (hb : b ∈ dyadicNatBucket (Icc 1 N) k) (hc : c ∈ dyadicNatBucket (Icc 1 N) l) :
    Y/128 ≤ ((d*a*b*c : ℕ) : ℝ) ∧ ((d*a*b*c : ℕ) : ℝ) ≤ 64*Real.exp 2*Y := by
  have hp : ∀ n ∈ Icc 1 N, 0 < n := fun n hn => (mem_Icc.mp hn).1
  have h := retained_four_dyadic_product_bounds _ (Icc 1 N) (Icc 1 N) (Icc 1 N) (Icc 1 N)
    hp hp hp hp (fun n hn => (mem_harmonic_common_natural_support hY).mp hn) hbox hd ha hb hc
  constructor <;> linarith [h.1, h.2]
end Bounty
end
section
open Finset
namespace Bounty
section Energy
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g, ∀ p : ↥(P g), NeZero p.val]
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (V : Fin N → ℝ) (ρ : ℝ) (hV : ∀ g, V g ≠ 0)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (retention : Fin (n + 1) → ℝ)
  (S : Finset (PhysicalSelectedData P ell C)) (w : PhysicalSelectedData P ell C → ℂ)
end Energy
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Term
variable {I : Type*} {N J ell n : ℕ} {P : Fin N → Finset ℕ}
  [∀ a : PhysicalPrime P, NeZero a.2.val]
  (V : Fin N → ℝ) (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
  (β : PhysicalPrime P → ℝ) (B : ℕ)
end Term
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Normalization
variable {I : Type*} {N J ell n : ℕ} {P : Fin N → Finset ℕ}
  [∀ a : PhysicalPrime P, NeZero a.2.val]
  (V : Fin N → ℝ) (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
end Normalization
end Bounty
end
section
open scoped Classical
namespace Bounty
section Coefficient
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (cut : ℕ → Fin N → Finset (Fin J)) (ζ : Fin n → ℝ)
  (K : ∀ j, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C j) → ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalLocalCoefficientPhase :
    (tag : Option (Fin (n + 1) ⊕ Fin n)) →
    (s : FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B) →
    PhysicalFullLedgerEvent C k tag s → ℂ
  | none, _, _ => 1
  | some (.inl _), _, _ => 1
  | some (.inr j), s, e =>
      physicalActiveCoefficient (cut (4 * j.val + 2)) (cut (4 * j.val + 3))
        (C j) (ζ j) (K j) (fun g => (s.2 g).1)
        (fun g => ((physicalFullLedgerEventTarget C k (some (.inr j)) s e).2 g).1) e.1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_local_coefficient_nonedge (i : ℕ) (hi : i % 4 ≠ 2)
    (s : FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B)
    (e : PhysicalFullLedgerEvent C k (physicalSelectedFineTag n i) s) :
    physicalLocalCoefficientPhase C k cut ζ K (physicalSelectedFineTag n i) s e = 1 := by
  have hgood (j : Fin n) : physicalSelectedFineTag n i ≠ some (.inr j) := by
    intro h
    unfold physicalSelectedFineTag at h
    split_ifs at h; simp_all
  generalize ht : physicalSelectedFineTag n i = tag at e ⊢
  cases tag with
  | none => rfl
  | some tag =>
    cases tag with
    | inl j => rfl
    | inr j => exact (hgood j ht).elim
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_local_coefficient_edge_observation
    (j : Fin n) (before after : Fin N → Finset (Fin J))
    (tag : Option (Fin (n + 1) ⊕ Fin n)) (htag : tag = some (.inr j))
    (s : FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B)
    (e : PhysicalFullLedgerEvent C k tag s) :
    physicalLocalCoefficientPhase C k cut ζ K tag s e =
      physicalObservedCoefficient C cut ζ K j
        (physicalFullEventObservation C k before after tag s e)
        (fun g => (s.2 g).1)
        (fun g => ((physicalFullLedgerEventTarget C k tag s e).2 g).1) := by
  subst tag
  exact (physical_observed_coefficient_aux C cut ζ K j e.1 _ _).symm
end Coefficient
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem SourceAuxPreload.sub_index {N n : ℕ}
    {P : Fin N → Finset ℕ} (groups : Finset (Fin N))
    (B : ℕ) (hB : (Bounty.physicalPrimeGroups P groups).card ≤ B) (j : Fin (n+1)) :
    n - (j : ℕ) < n+1 := by
  omega
end Bounty
end
section
open Finset Filter
namespace Bounty
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem typeIIRestrict_Icc_weighted_sum (f : ℕ → ℝ) (w : ℕ → ℂ) (a b m n : ℕ) :
    (∑ i ∈ Ioc m n, (typeIIRestrict (Icc a b) f i : ℂ) * w i) =
      ∑ i ∈ Ioc (max m (a-1)) (min n b), (f i : ℂ) * w i := by
  classical
  have hset : (Ioc m n).filter (fun i => i ∈ Icc a b) =
      Ioc (max m (a-1)) (min n b) := by
    ext i
    simp only [mem_filter, mem_Ioc, mem_Icc, max_lt_iff, le_min_iff]
    omega
  calc
    _ = ∑ i ∈ (Ioc m n).filter (fun i => i ∈ Icc a b), (f i : ℂ) * w i := by
      rw [sum_filter]
      apply sum_congr rfl
      intro i _
      by_cases hi : i ∈ Icc a b <;> simp only [typeIIRestrict, hi, if_true, if_false,
        Complex.ofReal_zero, zero_mul]
    _ = _ := by rw [hset]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_Ioc_sum_le_rpow_of_dyadic {L B A : ℝ}
    (hA : 0 < A) (hL : 1 ≤ L) (hLbig : 2/Real.log 2+2 ≤ L)
    (g : ℕ → ℂ) (m n : ℕ) (hm : A ≤ ((m+1 : ℕ) : ℝ))
    (hn : (n : ℝ) ≤ Real.exp (2*L))
    (hlocal : ∀ Y : ℝ, A/2 ≤ Y → Y ≤ Real.exp (2*L) →
      ∀ lo hi : ℕ, lo ≤ hi → Y ≤ ((lo+1 : ℕ) : ℝ) → (hi : ℝ) ≤ 2*Y →
        ‖∑ i ∈ Ioc lo hi, g i‖ ≤ L^(-(B+2))) :
    ‖∑ i ∈ Ioc m n, g i‖ ≤ L^(-B) := by
  have hLpos : 0 < L := zero_lt_one.trans_le hL
  have hh := norm_Ioc_sum_le_dyadic_card g m n hA (Real.rpow_nonneg hLpos.le _) hm hn hlocal
  have hc := dyadicNatIndices_Ioc_card_le_exp_window hLpos.le m n hn
  have hcard : ((dyadicNatIndices (Ioc m n)).card : ℝ) ≤ L^2 := by
    have hmul := mul_le_mul_of_nonneg_right hLbig hLpos.le
    have hscale : 2*L/Real.log 2+2 ≤ (2/Real.log 2+2)*L := by
      calc
        _ = (2/Real.log 2)*L+2 := by ring
        _ ≤ _ := by nlinarith
    exact hc.trans (hscale.trans (by nlinarith [hmul]))
  calc
    _ ≤ ((dyadicNatIndices (Ioc m n)).card : ℝ) * L^(-(B+2)) := hh
    _ ≤ L^2 * L^(-(B+2)) := mul_le_mul_of_nonneg_right hcard (by positivity)
    _ = L^(-B) := by
      rw [← Real.rpow_two, ← Real.rpow_add hLpos]
      congr 1
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_exp_half_le_half_exp {a : ℝ} (ha : 0 < a) :
    ∀ᶠ L : ℝ in atTop, Real.exp ((a/2)*L) ≤ Real.exp (a*L)/2 := by
  filter_upwards [eventually_ge_atTop (Real.log 2/(a/2))] with L hL
  have hscale : Real.log 2 ≤ (a/2)*L := by
    have h := (div_le_iff₀ (half_pos ha)).mp hL
    nlinarith only [h]
  have htwo : 2 ≤ Real.exp ((a/2)*L) := by
    calc
      _ = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
      _ ≤ _ := Real.exp_le_exp.mpr hscale
  have heq : Real.exp (a*L) = Real.exp ((a/2)*L) * Real.exp ((a/2)*L) := by
    rw [← Real.exp_add]
    congr 1
    ring
  rw [heq]
  nlinarith [Real.exp_pos ((a/2)*L)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_rough_test_proxy_long_discrepancy (hZ : PrimitiveZeroFreeHalfPlane)
    {a γ S T B : ℝ} (ha : 0 < a) (hγ : 0 < γ) (hS : 0 ≤ S) (hT : 0 ≤ T)
    (hprecision : T+B+4 ≤ S) :
    ∀ᶠ L : ℝ in atTop,
      ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), (r : ℝ) ≤ L^T →
      ∀ t : ℝ, |t| ≤ L^T → ∀ m n : ℕ,
        Real.exp (a*L) ≤ ((m+1 : ℕ) : ℝ) → (n : ℝ) ≤ Real.exp (2*L) →
        ‖∑ i ∈ Ioc m n,
          ((roughTestIndicator γ L i-roughTestLogarithmicProxy γ L S i : ℝ) : ℂ)*
            harmonicMellinWeight t i*χ (i : ZMod r)‖ ≤ L^(-B) := by
  filter_upwards [eventually_rough_test_proxy_character_discrepancy hZ (half_pos ha) hγ
    (by norm_num : (0 : ℝ) < 2) hS hT (Bsave := B+2) (by linarith),
    eventually_exp_half_le_half_exp ha, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (2/Real.log 2+2)] with L hlocal hhalf hL hLbig
  intro r hr χ hrT t ht m n hm hn
  apply norm_Ioc_sum_le_rpow_of_dyadic (Real.exp_pos (a*L)) hL hLbig _ m n hm hn
  intro Y hY hYU lo hi hlohi hYlo hhi
  exact hlocal Y (hhalf.trans hY) hYU r χ hrT t ht lo hi hlohi hYlo hhi
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_prime_proxy_long_discrepancy (hZ : PrimitiveZeroFreeHalfPlane)
    {a S T B : ℝ} (ha : 0 < a) (hS : 0 ≤ S) (hT : 0 ≤ T)
    (hprecision : T+B+4 ≤ S) :
    ∀ᶠ L : ℝ in atTop,
      ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), (r : ℝ) ≤ L^T →
      ∀ t : ℝ, |t| ≤ L^T → ∀ m n : ℕ,
        Real.exp (a*L) ≤ ((m+1 : ℕ) : ℝ) → (n : ℝ) ≤ Real.exp (2*L) →
        ‖∑ i ∈ Ioc m n,
          (((if i.Prime then 1 else 0 : ℝ)-primeLogarithmicProxy L S i : ℝ) : ℂ)*
            harmonicMellinWeight t i*χ (i : ZMod r)‖ ≤ L^(-B) := by
  filter_upwards [eventually_prime_proxy_character_discrepancy hZ (half_pos ha)
    hS hT (Bsave := B+2) (by linarith),
    eventually_exp_half_le_half_exp ha, eventually_ge_atTop (1 : ℝ),
    eventually_ge_atTop (2/Real.log 2+2)] with L hlocal hhalf hL hLbig
  intro r hr χ hrT t ht m n hm hn
  apply norm_Ioc_sum_le_rpow_of_dyadic (Real.exp_pos (a*L)) hL hLbig _ m n hm hn
  intro Y hY _ lo hi hlohi hYlo hhi
  exact hlocal Y (hhalf.trans hY) r χ hrT t ht lo hi hlohi hYlo hhi
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem norm_typeIIRestrict_Icc_sum_le (f : ℕ → ℝ) (w : ℕ → ℂ)
    (a b m n : ℕ) {A U E : ℝ} (ha : 1 ≤ a)
    (hlo : A ≤ (a : ℝ)) (hhi : (b : ℝ) ≤ U)
    (hbound : ∀ lo hi : ℕ, A ≤ ((lo+1 : ℕ) : ℝ) → (hi : ℝ) ≤ U →
      ‖∑ i ∈ Ioc lo hi, (f i : ℂ)*w i‖ ≤ E) :
    ‖∑ i ∈ Ioc m n, (typeIIRestrict (Icc a b) f i : ℂ)*w i‖ ≤ E := by
  rw [typeIIRestrict_Icc_weighted_sum]
  apply hbound
  · exact hlo.trans (Nat.cast_le.mpr (by omega))
  · exact (Nat.cast_le.mpr (min_le_right n b)).trans hhi
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_ambient_rough_interval_typeII_discrepancy_uniform
    (hZ : PrimitiveZeroFreeHalfPlane) {γ vMax S T B : ℝ}
    (hγ : 0 < γ) (hv : vMax < 1) (hS : 0 ≤ S) (hT : 0 ≤ T)
    (hprecision : T+B+4 ≤ S) :
    ∀ᶠ L : ℝ in atTop, ∀ a v : ℝ, v ≤ vMax →
      ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), (r : ℝ) ≤ L^T →
      ∀ t : ℝ, |t| ≤ L^T → ∀ m n : ℕ,
        ‖∑ i ∈ Ioc m n, (ambientRoughIntervalTypeIIAlpha γ L S a v i : ℂ)*
          harmonicMellinWeight t i*χ (i : ZMod r)‖ ≤ L^(-B) := by
  filter_upwards [eventually_rough_test_proxy_long_discrepancy hZ
    (by linarith : 0 < 1-vMax) hγ hS hT hprecision,
    eventually_ge_atTop (Real.log 33), eventually_ge_atTop (0 : ℝ)] with L hlong hL hL0
  intro a v hvMax r hr χ hrT t ht m n
  have hlower : Real.exp ((1-vMax)*L) ≤ Real.exp ((1-v)*L) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (by linarith) hL0
  have h33 : (33 : ℝ) ≤ Real.exp L := by
    calc
      _ = Real.exp (Real.log 33) := (Real.exp_log (by norm_num)).symm
      _ ≤ _ := Real.exp_le_exp.mpr hL
  have hupper : 33*Real.exp L ≤ Real.exp (2*L) := by
    calc
      _ ≤ Real.exp L*Real.exp L := mul_le_mul_of_nonneg_right h33 (by positivity)
      _ = _ := by rw [← Real.exp_add]; congr 1; ring
  simp only [ambientRoughIntervalTypeIIAlpha, ambient_rough_cofactor_range_eq_Icc,
    mul_assoc]
  apply norm_typeIIRestrict_Icc_sum_le _ _ _ _ m n (Nat.le_max_left _ _)
    (A := Real.exp ((1-vMax)*L)) (U := Real.exp (2*L))
  · exact hlower.trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_max_right _ _)))
  · exact (Nat.cast_le.mpr (min_le_left _ _)).trans
      ((Nat.floor_le (by positivity)).trans hupper)
  · intro lo hi hlo hhi
    simpa only [mul_assoc] using hlong r χ hrT t ht lo hi hlo hhi
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_ambient_prime_typeII_discrepancy
    (hZ : PrimitiveZeroFreeHalfPlane) {S T B : ℝ}
    (hS : 0 ≤ S) (hT : 0 ≤ T) (hprecision : T+B+4 ≤ S) :
    ∀ᶠ L : ℝ in atTop, ∀ κ : ℝ, 0 ≤ κ → κ ≤ 1/50 →
      ∀ (r : ℕ) [NeZero r] (χ : DirichletCharacter ℂ r), (r : ℝ) ≤ L^T →
      ∀ t : ℝ, |t| ≤ L^T → ∀ m n : ℕ,
        ‖∑ i ∈ Ioc m n, (ambientPrimeTypeIIAlpha κ L S i : ℂ)*
          harmonicMellinWeight t i*χ (i : ZMod r)‖ ≤ L^(-B) := by
  filter_upwards [eventually_prime_proxy_long_discrepancy hZ
    (by norm_num : (0 : ℝ) < 2/5) hS hT hprecision,
    eventually_ge_atTop (0 : ℝ)] with L hlong hL
  intro κ hκ hκsmall r hr χ hrT t ht m n
  have hlower : Real.exp ((2/5 : ℝ)*L) ≤
      Real.exp (((1/2 : ℝ)-2*κ)*L) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (by linarith) hL
  have hupper : Real.exp (((1/2 : ℝ)+2*κ)*L) ≤ Real.exp (2*L) := by
    apply Real.exp_le_exp.mpr
    exact mul_le_mul_of_nonneg_right (by linarith) hL
  simp only [ambientPrimeTypeIIAlpha, ambient_balanced_typeII_range_eq_Icc, mul_assoc]
  apply norm_typeIIRestrict_Icc_sum_le _ _ _ _ m n (Nat.le_max_left _ _)
    (A := Real.exp ((2/5 : ℝ)*L)) (U := Real.exp (2*L))
  · exact hlower.trans ((Nat.le_ceil _).trans (Nat.cast_le.mpr (Nat.le_max_right _ _)))
  · exact (Nat.floor_le (by positivity)).trans hupper
  · intro lo hi hlo hhi
    simpa only [mul_assoc] using hlong r χ hrT t ht lo hi hlo hhi
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Paths
variable {S G I V K : Type} [Fintype S] [Fintype G] [DecidableEq G]
  [Fintype I] {Ps : S → Finset ℕ} {P : G → Type} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)] {J ell : ℕ} {M : G → ℕ}
  (shared : I → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : I → Type) [∀ i, Fintype (A i)]
  (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J → SharedActiveLabels P (shared i) → A i → G → ℤ)
  (kbig : ∀ _k : K, ∀ i, SharedActiveLabels P (shared i) → A i → ℤ)
  (ω : ∀ i, SharedActiveLabels P (shared i) → A i → ℝ)
  (μ : ∀ g, P g → ℝ) (qghost : V → ℝ) (ρ : ℝ) (Vb : G → ℝ)
  (Vs : S → ℝ) (qedge : K → ℝ)
  (phase : ∀ tag s, PhysicalMixedWordEvent (ell := ell) n shared B A Δ D tag s → ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedWordPathAction (steps : List (Option (V ⊕ K)))
    (pathPhase : ∀ s, FiniteEventPath (PhysicalMixedWordEvent (ell := ell) n shared B A Δ D)
      (physicalMixedWordTarget n shared B A Δ D kbig) steps s → ℂ)
    (F : PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B → ℂ) :=
  let _ : ∀ tag s, Fintype (PhysicalMixedWordEvent (V := V) (ell := ell) n shared B A Δ D tag s) :=
    physicalMixedWordEventFintype n shared B A Δ D
  finiteEventPathAction (PhysicalMixedWordEvent (ell := ell) n shared B A Δ D)
    (physicalMixedWordTarget n shared B A Δ D kbig)
    (physicalMixedWordWeight n shared B A Δ D kbig ω μ qghost ρ Vb Vs qedge) steps pathPhase F
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_word_eq_paths (steps : List (Option (V ⊕ K)))
    (F : PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B → ℂ) :
    finiteOperatorListAction
      (physicalMixedWordRow n shared B A Δ D kbig ω μ qghost ρ Vb Vs qedge phase) steps F =
    physicalMixedWordPathAction n shared B A Δ D kbig ω μ qghost ρ Vb Vs qedge steps
      (finiteEventLocalPhase (PhysicalMixedWordEvent (ell := ell) n shared B A Δ D)
        (physicalMixedWordTarget n shared B A Δ D kbig) phase steps) F := by
  let _ : ∀ tag s, Fintype (PhysicalMixedWordEvent (V := V) (ell := ell) n shared B A Δ D tag s) :=
    physicalMixedWordEventFintype n shared B A Δ D
  exact finite_phased_rows_eq_event_paths _ _ _ _ steps F
end Paths
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Packing
variable {S G I V K : Type} [Fintype S]
  {Ps : S → Finset ℕ} {P : G → Type}
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : G → ℕ}
  (shared : I → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : I → Type)
  (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J → SharedActiveLabels P (shared i) → A i → G → ℤ)
  (kbig : ∀ _k : K, ∀ i, SharedActiveLabels P (shared i) → A i → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedPathUnpack : ∀ ks r L x,
    FiniteEventPath (PhysicalMixedWordEvent (V := V) (ell := ell) n shared B A Δ D)
      (physicalMixedWordTarget n shared B A Δ D kbig) ks ((r, L), x) →
    Σ pl : PhysicalMixedSmallPlan (I := I) ks, PhysicalMixedPlannedBigPath n shared B A Δ D ks L pl x
  | [], _, _, _, _ => ⟨PUnit.unit, PUnit.unit⟩
  | none :: ks, r, L, x, ⟨⟨σ, τ⟩, p⟩ =>
      let z := physicalMixedPathUnpack ks r (physicalPermuteLabels σ L) (fullActivePermutation τ x) p
      ⟨(σ, z.1), ⟨ULift.up τ, z.2⟩⟩
  | some (.inl _) :: ks, r, L, x, ⟨e, p⟩ =>
      let z := physicalMixedPathUnpack ks r L (coupledGhostJointEventTarget M B x e) p
      ⟨z.1, ⟨ULift.up e, z.2⟩⟩
  | some (.inr k) :: ks, r, L, x, ⟨⟨i, a, ⟨R, ⟨_, e⟩⟩⟩, p⟩ =>
      let z := physicalMixedPathUnpack ks
        (physicalTranslateResidues r (kbig k i (productActiveMemorySplit (shared i) B x).1 a *
          (physicalSharedProduct (physicalSharedPrefix L) : ℕ))) R
        (fullActiveEdgeEventTarget n (shared i) B (fun _ => A i)
          (Δ k i (physicalSharedPrefix L)) (D k i (physicalSharedPrefix L)) x ⟨a, e⟩) p
      ⟨((i, R), z.1), ⟨⟨a, e⟩, z.2⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedPathPack : ∀ ks r L x,
    (Σ pl : PhysicalMixedSmallPlan (I := I) ks, PhysicalMixedPlannedBigPath n shared B A Δ D ks L pl x) →
    FiniteEventPath (PhysicalMixedWordEvent (V := V) (ell := ell) n shared B A Δ D)
      (physicalMixedWordTarget n shared B A Δ D kbig) ks ((r, L), x)
  | [], _, _, _, _ => PUnit.unit
  | none :: ks, r, L, x, ⟨(σ, pl), ⟨τ, p⟩⟩ =>
      ⟨(σ, τ.down), physicalMixedPathPack ks r (physicalPermuteLabels σ L)
        (fullActivePermutation τ.down x) ⟨pl, p⟩⟩
  | some (.inl _) :: ks, r, L, x, ⟨pl, ⟨e, p⟩⟩ =>
      ⟨e.down, physicalMixedPathPack ks r L
        (coupledGhostJointEventTarget M B x e.down) ⟨pl, p⟩⟩
  | some (.inr k) :: ks, r, L, x, ⟨((i, R), pl), ⟨⟨a, e⟩, p⟩⟩ =>
      ⟨⟨i, a, (R, ⟨(), e⟩)⟩, physicalMixedPathPack ks
        (physicalTranslateResidues r (kbig k i (productActiveMemorySplit (shared i) B x).1 a *
          (physicalSharedProduct (physicalSharedPrefix L) : ℕ))) R
        (fullActiveEdgeEventTarget n (shared i) B (fun _ => A i)
          (Δ k i (physicalSharedPrefix L)) (D k i (physicalSharedPrefix L)) x ⟨a, e⟩) ⟨pl, p⟩⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_path_pack_unpack (ks : List (Option (V ⊕ K))) r L x
    (p : FiniteEventPath (PhysicalMixedWordEvent (ell := ell) n shared B A Δ D)
      (physicalMixedWordTarget n shared B A Δ D kbig) ks ((r, L), x)) :
    physicalMixedPathPack n shared B A Δ D kbig ks r L x
      (physicalMixedPathUnpack n shared B A Δ D kbig ks r L x p) = p := by
  induction ks generalizing r L x with
  | nil => cases p; rfl
  | cons tag ks ih =>
    cases tag with
    | none =>
      rcases p with ⟨⟨σ, τ⟩, p⟩
      simp only [physicalMixedPathUnpack, physicalMixedPathPack]
      erw [Sigma.eta, ih]
    | some tag =>
      cases tag with
      | inl j =>
        rcases p with ⟨e, p⟩
        simp only [physicalMixedPathUnpack, physicalMixedPathPack]
        erw [Sigma.eta, ih]
      | inr k =>
        rcases p with ⟨⟨i, a, R, u, e⟩, p⟩
        cases u
        simp only [physicalMixedPathUnpack, physicalMixedPathPack]
        erw [Sigma.eta, ih]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_path_unpack_pack (ks : List (Option (V ⊕ K))) r L x
    (z : Σ pl : PhysicalMixedSmallPlan (Ps := Ps) (J := J) (ell := ell) (I := I) ks,
      PhysicalMixedPlannedBigPath n shared B A Δ D ks L pl x) :
    physicalMixedPathUnpack n shared B A Δ D kbig ks r L x
      (physicalMixedPathPack n shared B A Δ D kbig ks r L x z) = z := by
  induction ks generalizing r L x with
  | nil => rcases z with ⟨⟨⟩, ⟨⟩⟩; rfl
  | cons tag ks ih =>
    cases tag with
    | none =>
      rcases z with ⟨⟨σ, pl⟩, ⟨⟨τ⟩, p⟩⟩
      simp only [physicalMixedPathPack, physicalMixedPathUnpack]
      rw [ih]
    | some tag =>
      cases tag with
      | inl j =>
        rcases z with ⟨pl, ⟨⟨e⟩, p⟩⟩
        simp only [physicalMixedPathPack, physicalMixedPathUnpack]
        rw [ih]
      | inr k =>
        rcases z with ⟨⟨⟨i, R⟩, pl⟩, ⟨⟨a, e⟩, p⟩⟩
        simp only [physicalMixedPathPack, physicalMixedPathUnpack]
        rw [ih]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedPathPackingEquiv (ks : List (Option (V ⊕ K))) r L x :
    FiniteEventPath (PhysicalMixedWordEvent (ell := ell) n shared B A Δ D)
      (physicalMixedWordTarget n shared B A Δ D kbig) ks ((r, L), x) ≃
    Σ pl : PhysicalMixedSmallPlan (I := I) ks, PhysicalMixedPlannedBigPath n shared B A Δ D ks L pl x where
  toFun := physicalMixedPathUnpack n shared B A Δ D kbig ks r L x
  invFun := physicalMixedPathPack n shared B A Δ D kbig ks r L x
  left_inv := physical_mixed_path_pack_unpack n shared B A Δ D kbig ks r L x
  right_inv := physical_mixed_path_unpack_pack n shared B A Δ D kbig ks r L x
end Packing
end Bounty
end
section
namespace Bounty
section Schedule
variable {S I V K : Type} {Ps : S → Finset ℕ} {J ell : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_big_steps_tags (ks : List (Option (V ⊕ K)))
    (L : PhysicalMarkLists Ps J ell)
    (pl : PhysicalMixedSmallPlan (Ps := Ps) (J := J) (ell := ell) (I := I) ks) :
    (physicalMixedBigSteps ks L pl).map
      (Option.map (Sum.map id (fun key => key.1))) = ks := by
  induction ks generalizing L with
  | nil => rfl
  | cons tag ks ih =>
    cases tag with
    | none =>
      rcases pl with ⟨σ, pl⟩
      simpa only [physicalMixedBigSteps, List.map_cons, Option.map_none] using
        congrArg (none :: ·) (ih (physicalPermuteLabels σ L) pl)
    | some tag =>
      cases tag with
      | inl j =>
        simpa only [physicalMixedBigSteps, List.map_cons, Option.map_some, Sum.map_inl, id_eq] using
          congrArg (some (.inl j) :: ·) (ih L pl)
      | inr k =>
        rcases pl with ⟨⟨i, R⟩, pl⟩
        simpa only [physicalMixedBigSteps, List.map_cons, Option.map_some, Sum.map_inr] using
          congrArg (some (.inr k) :: ·) (ih R pl)
end Schedule
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Small
variable {S G I V K : Type} [Fintype S]
  {Ps : S → Finset ℕ} {P : G → Type}
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : G → ℕ}
  (shared : I → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : I → Type)
  (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J → SharedActiveLabels P (shared i) → A i → G → ℤ)
  (kbig : ∀ _k : K, ∀ i, SharedActiveLabels P (shared i) → A i → ℤ)
  (Vs : S → ℝ) (qedge : K → ℝ) (hV : ∀ g, 1 ≤ Vs g) (hq : ∀ k, qedge k ≤ 1)
end Small
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_ambient_rough_endpoint_group_free {c γ : ℝ}
    (hc : 0 < c) (hγ : 0 < γ) :
    ∀ᶠ L : ℝ in atTop, ∀ S a v : ℝ, ∀ m : ℕ,
      ambientRoughIntervalTypeIIAlpha γ L S a v m ≠ 0 →
      0 < m ∧ Disjoint m.primeFactors
        ((candidatePIndices c L).biUnion (candidatePBand (c*L))) := by
  filter_upwards [eventually_candidate_P_pool_below_rough_cutoff hc,
    eventually_ambient_rough_interval_typeII_properties hγ] with L hpool hrough
  intro S a v m hm
  obtain ⟨hmem, hprimes⟩ := (hrough S a v m).2 hm
  refine ⟨?_, prime_factors_disjoint_of_rough hpool hprimes⟩
  exact (mem_Icc.mp (mem_filter.mp hmem).1).1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_ambient_prime_endpoint_group_free {c : ℝ}
    (hc : 0 < c) (S : ℝ) (hS : 0 ≤ S) :
    ∀ᶠ L : ℝ in atTop, ∀ κ : ℝ, 0 ≤ κ → κ ≤ 1/50 → ∀ m : ℕ,
      ambientPrimeTypeIIAlpha κ L S m ≠ 0 →
      0 < m ∧ Disjoint m.primeFactors
        ((candidatePIndices c L).biUnion (candidatePBand (c*L))) := by
  filter_upwards [eventually_candidate_P_pool_below_rough_cutoff hc,
    eventually_balanced_typeII_coefficient_properties S hS] with L hpool hprime
  intro κ hκ hκmax m hm
  obtain ⟨hmem, hprimes⟩ := (hprime κ hκ hκmax m).2.2.2 hm
  refine ⟨?_, prime_factors_disjoint_of_rough hpool hprimes⟩
  exact (mem_Icc.mp (mem_filter.mp hmem).1).1
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_finite_root_term_mixed_unrestricted
    {I : Type*} {N J ell n : ℕ} {P : Fin N → Finset ℕ}
    [∀ a : PhysicalPrime P, NeZero a.2.val]
    (groups : Finset (Fin N)) (V : Fin N → ℝ) (patterns : Finset I)
    (C : I → Fin N → Finset (Fin J)) (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
      PhysicalAuxLabels P (C i) → ℂ)
    (L : PhysicalMarkLists P J ell)
    (p : Fin (n + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell)
    (hV : ∀ g, 0 < V g)
    (hP : ∀ g a, a ∈ P g → Nat.Prime a)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (hk : ∀ j : Fin (n + 1), ∀ g s,
      ¬ (((physicalPathSelectedEquiv patterns C (L, p)).2.2.1 j.castSucc g s).val : ℤ) ∣
        physicalPathSelectedMultiplier C k p j)
    (b : PhysicalPrime P → ℝ)
    (hb : ∀ a : PhysicalPrime P, a.1 ∈ groups →
      b a = 1 - (∑ j ∈ range (n + 2), (1 - physicalEndpointSchedule q (n + 1) j)) / a.2.val)
    (hb0 : ∀ a : PhysicalPrime P, a.1 ∈ groups → b a ≠ 0)
    (B : ℕ) (hB : (physicalPrimeGroups P groups).card ≤ B) :
    (physicalStateMass V J ell : ℂ) * physicalFiniteReturnScalar V patterns C ζ k K n L p *
      (physicalFiniteVertexExpectation C q k n L p : ℂ) =
    (∏ a ∈ physicalPrimeGroups P groups, b a : ℝ) *
      ∑ r : PhysicalGroupResidues P groupsᶜ,
        (∏ a : ↥(physicalPrimeGroups P groupsᶜ), 1 / (a.val.2.val : ℝ)) *
        (if physicalBareOffset C k (finitePathLabels p) (finitePathMarks L p) (n + 1) (n + 1) = 0 then
          (((physicalStateMass (fun g : ↥groupsᶜ => V g.val) J ell *
          ∏ j ∈ range (n + 1), physicalCompletionMass (fun g : ↥groupsᶜ => V g.val)
            (fun g => C (finitePathLabels p j).2.2.1.val g.val) ell : ℝ) : ℂ) *
          physicalMemoryWalkScalar V patterns C ζ K (finitePathLabels p) (finitePathMarks L p) (n + 1) *
          physicalGroupFiniteVertexWeight groupsᶜ C q k L p r *
          physicalGroupFiniteCappedHistory groups C q k
            (fun a => ((a.2.val : ℝ) * b a)⁻¹) V B L p) else 0) := by
  rw [physical_finite_root_term_partial_unrestricted
    groups V patterns C q ζ k K L p hV hP hdis hk b hb hb0]
  by_cases ho : physicalBareOffset C k (finitePathLabels p) (finitePathMarks L p) (n + 1) (n + 1) = 0
  · simp only [if_pos ho]
    rw [← physical_group_residue_vertex_pool_expectation groupsᶜ hdis hP]
    rw [← physical_group_finite_path_capped_eq_run_product groups C k L p
      (fun j => 1 - physicalEndpointSchedule q (n + 1) j)
      (fun a => ((a.2.val : ℝ) * b a)⁻¹) V B hB]
    rw [physical_group_path_mass_restriction]
    simp only [physicalGroupFiniteVertexWeight, physicalGroupFiniteCappedHistory,
      Complex.ofReal_sum, Complex.ofReal_mul, mul_sum, sum_mul]
    apply sum_congr rfl
    intro r _
    ring
  · simp only [if_neg ho, mul_zero, sum_const_zero]
end Bounty
end
section
namespace Bounty
variable {S I V K : Type} {Ps : S → Finset ℕ} {J ell : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalBlockFineSteps (bs : List (V × K)) (last : V) : List (Option (V ⊕ K)) :=
  bs.flatMap (fun b => [some (.inl b.1), none, some (.inr b.2), none]) ++
    [some (.inl last)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PhysicalSmallBlockData (Ps : S → Finset ℕ) (J ell : ℕ) (I : Type) :=
  I × PhysicalMarkLists Ps J ell × PhysicalPermutations S J ell × PhysicalPermutations S J ell
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalSmallBlockPlanPack (last : V) : ∀ bs : List (V × K),
    (Fin bs.length → PhysicalSmallBlockData Ps J ell I) →
    PhysicalMixedSmallPlan (Ps := Ps) (J := J) (ell := ell) (I := I)
      (physicalBlockFineSteps bs last)
  | [], _ => PUnit.unit
  | _ :: bs, d =>
    ((d 0).2.2.1, (((d 0).1, physicalPermuteLabels (d 0).2.2.2 (d 0).2.1),
      (physicalInversePermutations (d 0).2.2.2,
        physicalSmallBlockPlanPack last bs (fun j => d j.succ))))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSmallBlockPlanUnpack (last : V) : ∀ bs : List (V × K),
    PhysicalMixedSmallPlan (Ps := Ps) (J := J) (ell := ell) (I := I)
      (physicalBlockFineSteps bs last) →
    (Fin bs.length → PhysicalSmallBlockData Ps J ell I)
  | [], _ => Fin.elim0
  | _ :: bs, p => Fin.cons
    (p.2.1.1, physicalPermuteLabels p.2.2.1 p.2.1.2, p.1,
      physicalInversePermutations p.2.2.1)
    (physicalSmallBlockPlanUnpack last bs p.2.2.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_block_plan_unpack_pack (last : V) (bs : List (V × K))
    (d : Fin bs.length → PhysicalSmallBlockData Ps J ell I) :
    physicalSmallBlockPlanUnpack last bs (physicalSmallBlockPlanPack last bs d) = d := by
  induction bs with
  | nil => funext j; exact Fin.elim0 j
  | cons b bs ih =>
    funext j
    refine Fin.cases ?_ (fun i => ?_) j
    · simp only [physicalSmallBlockPlanUnpack, physicalSmallBlockPlanPack, Fin.cons_zero,
        physical_permute_inverse]
      rfl
    · exact congrFun (ih (d := fun j => d j.succ)) i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_block_plan_pack_unpack (last : V) (bs : List (V × K))
    (p : PhysicalMixedSmallPlan (Ps := Ps) (J := J) (ell := ell) (I := I)
      (physicalBlockFineSteps bs last)) :
    physicalSmallBlockPlanPack last bs (physicalSmallBlockPlanUnpack last bs p) = p := by
  induction bs with
  | nil => change (PUnit.unit : PUnit) = p; exact Subsingleton.elim _ _
  | cons b bs ih =>
    rcases p with ⟨σ, ⟨i, R⟩, κ, p⟩
    simp only [physicalSmallBlockPlanPack, physicalSmallBlockPlanUnpack, Fin.cons_zero,
      Fin.cons_succ, physical_permute_inverse]
    change (σ, ((i, R), (κ, physicalSmallBlockPlanPack last bs
      (physicalSmallBlockPlanUnpack last bs p)))) = _
    exact congrArg (fun q => (σ, ((i, R), (κ, q)))) (ih p)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSmallBlockPlanEquiv (last : V) (bs : List (V × K)) :
    (Fin bs.length → PhysicalSmallBlockData Ps J ell I) ≃
    PhysicalMixedSmallPlan (Ps := Ps) (J := J) (ell := ell) (I := I)
      (physicalBlockFineSteps bs last) where
  toFun := physicalSmallBlockPlanPack last bs
  invFun := physicalSmallBlockPlanUnpack last bs
  left_inv := physical_small_block_plan_unpack_pack last bs
  right_inv := physical_small_block_plan_pack_unpack last bs
end Bounty
end
section
open Finset Filter MeasureTheory
namespace Bounty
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
end Owner
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem sum_typeIIRestrict_dyadic (M : Finset ℕ) (α : ℕ → ℝ) {n : ℕ} (hn : n ∈ M) :
    (∑ k ∈ dyadicNatIndices M, typeIIRestrict (dyadicNatBucket M k) α n) = α n := by
  classical
  have hidx : n.log2 ∈ dyadicNatIndices M := mem_image_of_mem Nat.log2 hn
  simp [typeIIRestrict,dyadicNatBucket,hn,hidx]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shifted_typeII_bilinear_eq_dyadic_restrictions
    (T : Finset ℕ) (μ α β : ℕ → ℝ) (H : ℕ) (hT : ∀ u ∈ T, 2*u+1 ≤ H) :
    shiftedTypeIIBilinear T μ α β =
      ∑ i ∈ dyadicNatIndices (Icc 1 H), ∑ j ∈ dyadicNatIndices (Icc 1 H),
        shiftedTypeIIBilinear T μ (typeIIRestrict (dyadicNatBucket (Icc 1 H) i) α)
          (typeIIRestrict (dyadicNatBucket (Icc 1 H) j) β) := by
  classical
  unfold shiftedTypeIIBilinear
  simp_rw [sum_comm (s := dyadicNatIndices (Icc 1 H)) (t := shiftedFactorPairs T)]
  apply sum_congr rfl
  intro v hv
  obtain ⟨hm,hn⟩ := shifted_factor_pairs_coordinate_bounds T H hT hv
  simp only [← mul_sum,← sum_mul]
  rw [sum_typeIIRestrict_dyadic _ _ hm,sum_typeIIRestrict_dyadic _ _ hn]
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_positive_proxy_gap_uniform_precision
    (hZ : PrimitiveZeroFreeHalfPlane) {c q : ℝ} {r : ℕ}
    (hc : 0 < c) (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcenter : (11 / 5 : ℝ) * (r : ℝ) * c = 1) :
    ∃ κ qCut b : ℝ, ∃ h N : ℕ, ∃ M : Fin N → ℝ,
      0 < κ ∧ κ ≤ 1 / 50 ∧ qCut = 1 / 2 - κ ∧ 0 < qCut ∧ qCut < 1 / 2 ∧
      0 < b ∧ b < qCut ∧ 1 ≤ h ∧ Even h ∧ b * (4 * (h : ℝ) + 2) < 1 / 2 ∧
      0 < N ∧
      (∀ i : Fin N,
        reciprocalGrid b qCut N (i : ℕ) < reciprocalGrid b qCut N ((i : ℕ) + 1) ∧
        0 < M i ∧ ∀ α ∈ Set.Icc (reciprocalGrid b qCut N (i : ℕ))
          (reciprocalGrid b qCut N ((i : ℕ) + 1)),
          buchstabDensity (reciprocalGrid b qCut N (i : ℕ)) (1 - α) ≤ M i) ∧
      (∑ i : Fin N, M i * Real.log
        (reciprocalGrid b qCut N ((i : ℕ) + 1) / reciprocalGrid b qCut N (i : ℕ))) ≤
          buchstabDensity b 1 - 1 + 1 / 16 ∧
      ∃ J : ℕ, ∀ S : ℝ, 0 ≤ S → ∀ jStar : ℕ, J < jStar → ∀ᶠ L : ℝ in atTop,
        ∀ (F : Fin N → Finset (ℕ × ℕ)) (u : Fin N → ℕ × ℕ → ℕ)
          (B : Finset (ℕ × ℕ)) (uB : ℕ × ℕ → ℕ),
        (∀ i, ∀ w ∈ F i, u i w ∈ arithmeticProductWindow 1 (Real.exp L) ∧
          w.1 ∈ primeBand (Real.exp (reciprocalGrid b qCut N (i : ℕ) * L))
            (Real.exp (reciprocalGrid b qCut N ((i : ℕ) + 1) * L)) ∧
          w.1 * w.2 = 2 * u i w + 1) →
        (∀ w ∈ B, balancedPairWindow κ L w ∧
          uB w ∈ arithmeticProductWindow 1 (Real.exp L) ∧ w.1 * w.2 = 2 * uB w + 1) →
        (shiftedSieveRatioConstant / 3) * candidateCoefficientWindowMass c L q r jStar / L ≤
          candidateShiftedRoughMass c L q r jStar (Real.exp (b * L)) -
            (∑ i : Fin N, ∑ w ∈ F i, candidateCoefficient c L q r jStar (u i w) *
              roughTestLogarithmicProxy (reciprocalGrid b qCut N (i : ℕ)) L S w.2) -
            ∑ w ∈ B, candidateCoefficient c L q r jStar (uB w) *
              primeLogarithmicProxy L S w.1 * primeLogarithmicProxy L S w.2 := by
  obtain ⟨Kpre, hKpre, hpre⟩ := exists_candidate_shifted_rough_mass_density_lower hZ
  obtain ⟨Cbal, hCbal, Jbal, hbal⟩ :=
    exists_candidate_balanced_logarithmic_prime_proxy_bound hc hr hq0 hq1 hcenter
  obtain ⟨κ, qCut, b, h, N, M, hκ, hκup, hqCut, hqCut0, hqCuthalf, hb, hbq,
    hh, heven, hlevel, hκloss, hN, hbins, hmesh, hmargin⟩ :=
      exists_positive_buchstab_mesh_parameters Kpre Cbal hCbal.le
  have hstart (i : Fin N) : 0 < reciprocalGrid b qCut N (i : ℕ) :=
    hb.trans_le (reciprocal_grid_mem hbq.le hN (Nat.le_of_lt i.isLt)).1
  have hend (i : Fin N) : reciprocalGrid b qCut N ((i : ℕ) + 1) < 1 / 2 :=
    (reciprocal_grid_mem hbq.le hN (Nat.succ_le_of_lt i.isLt)).2.trans_lt hqCuthalf
  have hgap (i : Fin N) : reciprocalGrid b qCut N ((i : ℕ) + 1) <
      1 - reciprocalGrid b qCut N (i : ℕ) := by
    have hs := (reciprocal_grid_mem hbq.le hN (Nat.le_of_lt i.isLt)).2
    have he := hend i
    linarith
  refine ⟨κ, qCut, b, h, N, M, hκ, hκup, hqCut,
    hqCut0, hqCuthalf, hb, hbq, hh, heven, hlevel, hN, hbins, hmesh, ?_⟩
  obtain ⟨Junbal, hunbal⟩ := exists_candidate_unbalanced_rough_finite_bins_upper_uniform_precision
    hZ hc hr hq0 hq1 hcenter hstart hstart (fun i => (hbins i).1.le) hend hgap
      (fun i => (hbins i).2.1.le) (fun i => (hbins i).2.2)
  obtain ⟨Jpre, hprebound⟩ := hpre c q b r h hc hr hq0 hq1 hcenter hb hh heven hlevel
  refine ⟨max Jpre (max Junbal Jbal), ?_⟩
  intro S hS jStar hj
  have hjpre : Jpre < jStar := lt_of_le_of_lt (le_max_left _ _) hj
  have hjunbal : Junbal < jStar := lt_of_le_of_lt
    ((le_max_left Junbal Jbal).trans (le_max_right Jpre _)) hj
  have hjbal : Jbal < jStar := lt_of_le_of_lt
    ((le_max_right Junbal Jbal).trans (le_max_right Jpre _)) hj
  have hd : 0 < shiftedSieveRatioConstant :=
    lt_of_lt_of_le zero_lt_one shifted_sieve_ratio_constant_bounds.1
  have hε : 0 < shiftedSieveRatioConstant / 24 := by positivity
  filter_upwards [hprebound jStar hjpre _ hε, hunbal S hS jStar hjunbal _ hε,
    hbal S hS, eventually_proxy_gap_reciprocal_bound (C := Cbal) hd] with L hpreL hunbalL hbalL htail
  intro F u B uB hF hB
  have hX : 0 ≤ candidateCoefficientWindowMass c L q r jStar := by
    apply sum_nonneg
    intro n hn
    exact candidate_coefficient_nonneg c L hq0 r jStar n
  have hu := hunbalL F u hF
  have hbL := hbalL κ hκ.le hκup jStar hjbal B uB
    (fun w hw => (hB w hw).1) (fun w hw => (hB w hw).2.2)
  have hm : shiftedSieveRatioConstant / 2 <
      (shiftedSieveRatioConstant * Mertens.primeProductLimitConstant / b) *
        (1 - Kpre * Real.exp (-(h : ℝ))) -
      shiftedSieveRatioConstant *
        (∑ i : Fin N, M i * Real.log
          (reciprocalGrid b qCut N ((i : ℕ) + 1) / reciprocalGrid b qCut N (i : ℕ))) -
      Cbal * κ := by
    convert hmargin using 1
    ring
  exact candidate_proxy_gap_arithmetic hd htail.1 hX htail.2 hm hpreL hu hbL
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem shifted_typeII_bilinear_complex_divisor_sum (T : Finset ℕ) (μ α β : ℕ → ℝ) :
    (shiftedTypeIIBilinear T μ α β : ℂ) =
      ∑ u ∈ T, (μ u : ℂ) * ∑ m ∈ (2*u+1).divisors, (α m : ℂ)*(β ((2*u+1)/m) : ℂ) := by
  rw [shifted_typeII_bilinear_complex_cast,sum_shifted_factor_pairs]
  apply sum_congr rfl
  intro u hu
  rw [mul_sum]
  apply sum_congr rfl
  intro m hm
  simp only [shifted_pair_index_of_dvd (Nat.mem_divisors.mp hm).1]
  ring
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Weight
variable {S G I V K : Type} [Fintype S]
  {Ps : S → Finset ℕ} {P : G → Type}
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : G → ℕ}
  (shared : I → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : I → Type)
  (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J → SharedActiveLabels P (shared i) → A i → G → ℤ)
  (kbig : ∀ _k : K, ∀ i, SharedActiveLabels P (shared i) → A i → ℤ)
  (Vs : S → ℝ) (qedge : K → ℝ)
end Weight
end Bounty
end
section
open Filter Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_free_factor_subexponential {c A ε : ℝ}
    (hc : 0 < c) (hA : 0 ≤ A) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (G : Type*) [Fintype G]
      (ι : G → candidatePIndices c L) (J : ℕ) (C : G → Finset (Fin J))
      (aux : PhysicalAuxLabels (fun g => candidatePBand (c*L) (ι g).val) C),
      (J*Fintype.card G : ℕ) ≤ A*Real.log L →
      (physicalFreeFactor C aux : ℝ) ≤ Real.exp (ε*L) := by
  obtain ⟨v, V, _, _, hpool⟩ := exists_candidate_P_pool_bounds hc
  filter_upwards [hpool, eventually_physical_free_factor_subexponential hA
    (by norm_num : (2/5 : ℝ) < 1) hε] with L hp he
  intro G _ ι J C aux hslots
  exact he G (fun g => candidatePBand (c*L) (ι g).val) J C aux
    (fun g p hpg => ((hp.2.2.2.2.2 (ι g).val (ι g).property).2.2 p hpg).2.2) hslots
end Bounty
end
section
open Filter Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_harmonic_log_linear {c A ε : ℝ}
    (hc : 0 < c) (hA : 0 ≤ A) (hε : 0 < ε) :
    ∀ᶠ L : ℝ in atTop, ∀ (G : Type*) [Fintype G]
      (ι : G → candidatePIndices c L) (J : ℕ) (C : G → Finset (Fin J))
      (aux : PhysicalAuxLabels (fun g => candidatePBand (c*L) (ι g).val) C),
      (J*Fintype.card G : ℕ) ≤ A*Real.log L →
      ∀ Z : ℝ, 0 < Z → 1 ≤ Z*(physicalFreeFactor C aux : ℝ) →
      3*Z < Real.exp (4*L) →
      Real.log (⌈3*Z*(physicalFreeFactor C aux : ℝ)⌉₊ : ℝ) ≤ (4+ε)*L := by
  obtain ⟨v, V, _, _, hpool⟩ := exists_candidate_P_pool_bounds hc
  filter_upwards [hpool, eventually_physical_harmonic_log_linear hA
    (by norm_num : (2/5 : ℝ) < 1) hε] with L hp he
  intro G _ ι J C aux hslots Z hZ hprod hcut
  exact he G (fun g => candidatePBand (c*L) (ι g).val) J C aux
    (fun g p hpg => ((hp.2.2.2.2.2 (ι g).val (ι g).property).2.2 p hpg).1)
    (fun g p hpg => ((hp.2.2.2.2.2 (ι g).val (ι g).property).2.2 p hpg).2.2)
    hslots Z hZ hprod hcut
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_error_power_envelope {L M energy m C : ℝ}
    (hL : 0 < L) (hM0 : 0 ≤ M) (hM : M ≤ L^m)
    (he0 : 0 ≤ energy) (he : energy ≤ L^(31 : ℝ)) :
    M*M*(L^C*L^C*L^C)^2*energy ≤ L^(2*m+6*C+31) := by
  calc
    _ ≤ L^m*L^m*(L^C*L^C*L^C)^2*L^(31 : ℝ) := by gcongr
    _ = _ := by
      simp only [← Real.rpow_mul_natCast hL.le, ← Real.rpow_add hL]
      congr 1
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_free_error_power_envelope {L common H T E : ℝ}
    (hL : 2 ≤ L) (hc0 : 0 ≤ common) (hc : common ≤ L^T)
    (hH0 : 0 ≤ H) (hH : H ≤ L^E) :
    2*common*H ≤ L^(T+E+1) := by
  have hL0 : 0 < L := by linarith
  calc
    _ ≤ L*L^T*L^E := by gcongr
    _ = _ := by
      nth_rw 1 [← Real.rpow_one L]
      rw [← Real.rpow_add hL0, ← Real.rpow_add hL0]
      congr 1
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_error_decay_absorb {L common T D : ℝ}
    (hL : 0 < L) (hc : common ≤ L^T) :
    common*L^(-(D+T+1)) ≤ L^(-D-1) := by
  calc
    _ ≤ L^T*L^(-(D+T+1)) := mul_le_mul_of_nonneg_right hc (Real.rpow_nonneg hL.le _)
    _ = _ := by rw [← Real.rpow_add hL]; congr 1; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_two_errors_absorb {L D : ℝ} (hL : 2 ≤ L) :
    L^(-D-1)+L^(-D-1) ≤ L^(-D) := by
  have hL0 : 0 < L := by linarith
  calc
    _ = 2*L^(-D-1) := by ring
    _ ≤ L*L^(-D-1) := mul_le_mul_of_nonneg_right hL (Real.rpow_nonneg hL0.le _)
    _ = _ := by
      nth_rw 1 [← Real.rpow_one L]
      rw [← Real.rpow_add hL0]
      congr 1
      ring
end Bounty
end
section
open scoped Classical
namespace Bounty
section Original
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (retention : Fin (n + 1) → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
end Original
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
end Bounty
end
section
open Finset Filter Real
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_typeII_determinant_le_half_exp {b K : ℝ}
    (hb : 0 < b) (hK : 0 ≤ K) :
    ∀ᶠ L : ℝ in atTop,
      (typeIIAdmissibleDeterminantBound L K : ℝ) ≤ exp (b*L)/2 := by
  have hgrowth := eventually_mul_rpow_log_add_le_rpow
    (a := (0 : ℝ)) (b := (1 : ℝ)) (c := b)
    (by norm_num) (by norm_num) hb (K+88) (log 6)
  filter_upwards [hgrowth,eventually_ge_atTop (1 : ℝ)] with L hg hL
  have hL0 : 0 < L := zero_lt_one.trans_le hL
  simp only [rpow_zero,rpow_one,mul_one] at hg
  have hlog : log (6*L^(K+88)) ≤ b*L := by
    rw [log_mul (by norm_num) (by positivity),log_rpow hL0]
    linarith
  have hexp : 6*L^(K+88) ≤ exp (b*L) := by
    calc
      _ = exp (log (6*L^(K+88))) := (exp_log (by positivity)).symm
      _ ≤ _ := exp_le_exp.mpr hlog
  have hdet := determinant_bound_le_three_rpow_public hL hK
  linarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_typeII_original_harmonic_shift_small {b K : ℝ}
    (hb : 0 < b) (hK : 0 ≤ K) :
    ∀ᶠ L : ℝ in atTop, ∀ U V : ℝ,
      exp (b*L) ≤ U → U ≤ exp L → exp (b*L) ≤ V → V ≤ exp L →
      ∀ k ∈ Icc (-(typeIIAdmissibleDeterminantBound L K : ℤ))
        (typeIIAdmissibleDeterminantBound L K : ℤ),
      ∀ j ∈ range (typeIISmoothDyadicCount L),
      |(k : ℝ)| ≤ typeIISmoothDyadicScale U V (U*L^(-K)) j/4 := by
  filter_upwards [eventually_typeII_determinant_le_half_exp hb hK,
    eventually_typeII_harmonic_scale_lower hb hK] with L hdet hscale
  intro U V hUlo _hUhi hVlo _hVhi k hk j _hj
  have hk' : |(k : ℝ)| ≤ (typeIIAdmissibleDeterminantBound L K : ℝ) := by
    apply abs_le.mpr
    obtain ⟨hklo,hkhi⟩ := mem_Icc.mp hk
    constructor
    · exact_mod_cast hklo
    · exact_mod_cast hkhi
  have hZ := hscale U V hUlo hVlo j
  linarith
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_common_cutoff_scaled_zero_of_not_mem {Y x : ℝ} (hY : 0 < Y)
    (hx : x ∉ Set.Icc (Y / 8) (4 * Real.exp 2 * Y)) :
    harmonicCommonCutoff (x / Y) = 0 := by
  by_contra hne
  have hs := harmonic_common_cutoff_scaled_support hY hne
  exact hx ⟨hs.1.le, hs.2.le⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_common_phased_target_zero_of_not_mem {Y : ℝ} (hY : 0 < Y)
    (b : ℝ) (G : ℤ → ℂ) (n : ℤ)
    (hn : (n : ℝ) ∉ Set.Icc (Y / 8) (4 * Real.exp 2 * Y)) :
    physicalPhase b n.natAbs * ((harmonicCommonCutoff ((n : ℝ) / Y) : ℂ) * G n) = 0 := by
  rw [harmonic_common_cutoff_scaled_zero_of_not_mem hY hn]
  simp only [Complex.ofReal_zero, zero_mul, mul_zero]
end Bounty
end
section
open Finset MeasureTheory
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def harmonicCellSource (Y Z a v : ℝ) (F : ℤ → ℂ) (n : ℤ) : ℂ :=
  physicalMellinSource Y Z v (fun m => physicalPhase (-a) m.natAbs *
    ((harmonicCommonCutoff ((m : ℝ)/Y) : ℂ)*F m)) n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def harmonicCellTarget (Y b : ℝ) (G : ℤ → ℂ) (n : ℤ) : ℂ :=
  physicalPhase b n.natAbs*((harmonicCommonCutoff ((n : ℝ)/Y) : ℂ)*G n)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def harmonicCellPairing (Y Z a b v : ℝ) (δ : ℤ) (F G : ℤ → ℂ) : ℂ :=
  ∑ n ∈ harmonicCommonSupport Y, star (harmonicCellSource Y Z a v F n)*
    harmonicCellTarget Y b G (n+δ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem harmonic_cell_sum_eq_mellin {Z H : ℝ} (hZ : 0 < Z) (hH : 0 < H)
    {d : ℕ} (hHd : H ≤ (d : ℝ)) (hdH : (d : ℝ) ≤ Real.exp 2*H)
    {k : ℤ} (hk : |(k : ℝ)| ≤ Z/4) (a b : ℝ) (F G : ℤ → ℂ) :
    physicalPhase (-(a+b)) d *
      (∑ n ∈ harmonicPositiveSupport Z k d,
        ((typeIIHarmonicDyadic ((n : ℝ)/(Z*(d : ℝ))) : ℂ)/(n : ℂ))*
          physicalPhase a n.natAbs*physicalPhase b (n+k*(d : ℤ)).natAbs*
          star (F n)*G (n+k*(d : ℤ))) =
      ((Z*H : ℝ) : ℂ)⁻¹ * ∫ v : ℝ,
        harmonicLogFourier v*physicalPhase (-(a+b+2*Real.pi*v)) d*
          harmonicCellPairing (Z*H) Z a b (2*Real.pi*v) (k*(d : ℤ)) F G := by
  let Y := Z*H
  let T := harmonicCommonSupport Y
  let δ : ℤ := k*(d : ℤ)
  let Fc := fun n : ℤ => (harmonicCommonCutoff ((n : ℝ)/Y) : ℂ)*F n
  let Gc := fun n : ℤ => (harmonicCommonCutoff ((n : ℝ)/Y) : ℂ)*G n
  let c := fun n : ℤ => physicalPhase (-(a+b)) d *
    ((n : ℂ)⁻¹*physicalPhase a n.natAbs*physicalPhase b (n+δ).natAbs*star (Fc n)*Gc (n+δ))
  have hY : 0 < Y := mul_pos hZ hH
  have hdr : (0 : ℝ) < d := hH.trans_le hHd
  have hd : 0 < d := by exact_mod_cast hdr
  have hTpos : ∀ n ∈ T, 0 < n := fun n hn => harmonic_common_support_positive hY hn
  have hleft : physicalPhase (-(a+b)) d *
      (∑ n ∈ harmonicPositiveSupport Z k d,
        ((typeIIHarmonicDyadic ((n : ℝ)/(Z*(d : ℝ))) : ℂ)/(n : ℂ))*
          physicalPhase a n.natAbs*physicalPhase b (n+δ).natAbs*star (F n)*G (n+δ)) =
      ∑ n ∈ T, c n*(typeIIHarmonicDyadic ((n : ℝ)/(Z*(d : ℝ))) : ℂ) := by
    rw [mul_sum]
    trans ∑ n ∈ harmonicPositiveSupport Z k d,
      (typeIIHarmonicDyadic ((n : ℝ)/(Z*(d : ℝ))) : ℂ)*c n
    · apply sum_congr rfl
      intro n hn
      by_cases hψ : typeIIHarmonicDyadic ((n : ℝ)/(Z*(d : ℝ))) = 0
      · simp only [hψ, Complex.ofReal_zero, zero_div, zero_mul, mul_zero]
      · have hw := harmonic_common_window_of_scale hZ hH hHd hdH hk hψ
        have hχn := harmonic_common_cutoff_scaled_eq_one hY ⟨hw.1.1.le, hw.1.2.le⟩
        have hχz := harmonic_common_cutoff_scaled_eq_one hY ⟨hw.2.1.le, hw.2.2.le⟩
        dsimp only [c, Fc, Gc]
        rw [hχn, hχz]
        simp only [Complex.ofReal_one, one_mul]
        ring
    · rw [harmonic_sum_common_support hZ hH hHd hdH hk c]
      apply sum_congr rfl
      intro n _
      exact mul_comm _ _
  have he := finite_mellin_sum_representation T harmonicLogFourier (fun v => 2*Real.pi*v)
    harmonic_log_fourier_integrable (by fun_prop) c
    (fun n => (n : ℝ)/(Z*(d : ℝ))) (fun t => (typeIIHarmonicDyadic t : ℂ)) (by
      intro n hn _
      apply harmonic_dyadic_mellin_representation
      exact div_pos (by exact_mod_cast hTpos n hn) (mul_pos hZ hdr))
  rw [hleft, he, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [] with v
  dsimp only [harmonicCellPairing]
  rw [mul_sum, mul_sum, mul_sum]
  apply sum_congr rfl
  intro n hn
  have hp := physical_mellin_phased_edge_normalized Y Z a b (2*Real.pi*v) d n (n+δ)
    Fc Gc hY.ne' hZ.ne' hd.ne' (hTpos n hn).ne'
  dsimp only [harmonicCellSource, harmonicCellTarget, c]
  dsimp only [Fc, Gc] at hp
  calc
    _ = harmonicLogFourier v *
        (physicalPhase (-(a+b)) d*physicalMellinPhase (2*Real.pi*v) ((n : ℝ)/(Z*(d : ℝ)))*
          ((n : ℂ)⁻¹*physicalPhase a n.natAbs*physicalPhase b (n+δ).natAbs*
            star (Fc n)*Gc (n+δ))) := by ring
    _ = _ := by rw [← hp]; ring
end Bounty
end
section
open Finset Filter
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem supported_dyad_log_product {L : ℝ} {U W : ℕ}
    (hL : 2 ≤ L) (hU : 0 < U) (hW : 0 < W)
    (hlogU : Real.log (U : ℝ) ≤ L) (hlogW : Real.log (W : ℝ) ≤ L) :
    Real.log ((U : ℝ)*W) ≤ L^(2 : ℝ) := by
  rw [Real.log_mul (by exact_mod_cast Nat.ne_of_gt hU) (by exact_mod_cast Nat.ne_of_gt hW),
    Real.rpow_two]
  nlinarith
end Bounty
end
section
open Finset Classical
namespace Bounty
section Weighted
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g, ∀ p : ↥(P g), NeZero p.val]
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (q : Fin (n + 1) → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
  (cut : ℕ → Fin N → Finset (Fin J))
  [Fintype (PhysicalSelectedData P ell C)]
  (w : PhysicalSelectedData P ell C → ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalOriginalWeightedMoment
    (f : PhysicalFullBoundedState P J ell B → ℂ) (x : PhysicalFullBoundedState P J ell B) : ℂ :=
  let sizes := fun g (p : ↥(P g)) => p.val
  let S := fun j g => physicalFullSharedIndices (ell := ell) (C j g)
  let A := fun j (_ : SharedActiveLabels (fun g => ↥(P g)) (S j)) => PhysicalAuxLabels P (C j)
  let Δ := fun j => physicalFullEdgeDelta (ell := ell) (C j) (k j)
  let D := fun j => physicalFullEdgeD (ell := ell) (C j)
  let steps := (List.range (4 * n + 1)).map (physicalSelectedFineTag n)
  let _ := fullPermutationMixedEventFintype (J := Fin (n + 1)) sizes S B A Δ D
  let _ := finiteEventPathFintype (FullPermutationMixedEvent sizes S B A Δ D)
    (fullPermutationMixedEventTarget sizes S B A Δ D) steps x
  ∑ p : FullPermutationMixedPath sizes S B A Δ D steps x,
    (physicalOriginalFineWeight C k ω β q ρ V x p *
      physicalSelectedDataRecordPhase C cut univ w
        (physicalOriginalFineRecord C k cut x p)) *
    f (finiteEventPathTerminal (FullPermutationMixedEvent sizes S B A Δ D)
      (fullPermutationMixedEventTarget sizes S B A Δ D) steps x p)
end Weighted
end Bounty
end
section
open Finset MeasureTheory Filter
namespace Bounty
end Bounty
end
section
open Finset MeasureTheory Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def harmonicNormalizedFourBoxError (Y s R : ℝ) (D A B C : Finset ℕ)
    (δ α β γ : ℕ → ℂ) : ℂ :=
  (∑ d ∈ D, ∑ a ∈ A, ∑ b ∈ B, ∑ c ∈ C,
    (δ d * α a * β b * γ c) *
      ((harmonicCommonCutoff (((d*a*b*c : ℕ) : ℝ) / Y) /
        ((d*a*b*c : ℕ) : ℝ) : ℝ) : ℂ) *
      physicalMellinPhase s ((d*a*b*c : ℕ) : ℝ)) -
    ∫ u in {u : ℝ | ‖u‖ ≤ R},
      harmonicWindowLogFourier u * physicalMellinPhase (-2 * Real.pi * u) Y *
        ((∑ d ∈ D, δ d * harmonicMellinWeight (s + 2 * Real.pi * u) d) *
          (∑ a ∈ A, α a * harmonicMellinWeight (s + 2 * Real.pi * u) a) *
          (∑ b ∈ B, β b * harmonicMellinWeight (s + 2 * Real.pi * u) b) *
          (∑ c ∈ C, γ c * harmonicMellinWeight (s + 2 * Real.pi * u) c))
end Bounty
end
section
open scoped Classical
namespace Bounty
section History
variable {I K : Type} {N J ell B : ℕ} {P : Fin N → Finset ℕ}
  (C : K → Fin N → Finset (Fin J)) (k : K → ℤ)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (ρ : ℝ) (V : Fin N → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalFullHistoryPhase (steps : List (Option (I ⊕ K)))
    (x : PhysicalFullBoundedState P J ell B)
    (p : FullPermutationMixedPath (fun g (p : P g) => p.val)
      (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B
      (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)) steps x) : ℂ :=
  deterministicLedgerPhase
    (FullPermutationMixedEvent (fun g (p : P g) => p.val)
      (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B
      (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)))
    (fullPermutationMixedEventTarget (fun g (p : P g) => p.val)
      (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B
      (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)))
    (fullMixedLedgerUpdate (fun g (p : P g) => p.val)
      (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B
      (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)))
    (fun tag H x e => physicalFullLedgerEventPhase C k ω β ρ V tag (H, x) e)
    steps (fullActiveInitialLedger x) x p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_full_history_phase_eq_induced (steps : List (Option (I ⊕ K)))
    (x : PhysicalFullBoundedState P J ell B)
    (p : FullPermutationMixedPath (fun g (p : P g) => p.val)
      (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B
      (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j)) steps x) :
    physicalFullHistoryPhase C k ω β ρ V steps x p =
    fullMixedLedgerInducedPhase (fun g (p : P g) => p.val)
      (fun j g => physicalFullSharedIndices (ell := ell) (C j g)) B
      (fun j _ => PhysicalAuxLabels P (C j))
      (fun j => physicalFullEdgeDelta (C j) (k j)) (fun j => physicalFullEdgeD (C j))
      steps fullActiveInitialLedger
      (finiteEventLocalPhase (PhysicalFullLedgerEvent C k) (physicalFullLedgerEventTarget C k)
        (physicalFullLedgerEventPhase C k ω β ρ V) steps) x p :=
  deterministic_ledger_phase_eq_lifted _ _ _ _ steps (fullActiveInitialLedger x) x p
end History
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem restricted_interval_rough_properties (L : ℝ) (lo hi : ℕ) (f : ℕ → ℝ)
    {q : ℕ} (hq : 0 < q) (hqW : (q : ℝ) ≤ Real.exp (Real.sqrt L))
    (hf : ∀ n, |f n| ≤ 1)
    (hrough : ∀ n, f n ≠ 0 → ∀ p ∈ n.primeFactors, Real.exp (Real.sqrt L) < (p : ℝ)) :
    (∀ n, ‖(typeIIRestrict (Ioc lo hi) f n : ℂ)‖ ≤ 1) ∧
    ∀ n ∈ (Ioc lo hi).filter (fun n => (typeIIRestrict (Ioc lo hi) f n : ℂ) ≠ 0),
      0 < n ∧ n.Coprime q := by
  constructor
  · intro n
    simpa only [Complex.norm_real,Real.norm_eq_abs] using
      typeIIRestrict_abs_le zero_le_one (fun n _ => hf n) n
  · intro n hn
    obtain ⟨hnI,hnz⟩ := mem_filter.mp hn
    have hn0 : 0 < n := (Nat.zero_le lo).trans_lt (mem_Ioc.mp hnI).1
    have hnR : typeIIRestrict (Ioc lo hi) f n ≠ 0 := by
      intro hz
      exact hnz (by rw [hz]; rfl)
    have hfn := ((typeIIRestrict_ne_zero_iff _ _ _).mp hnR).2
    have hqZ : (q : ℤ) ≠ 0 := by exact_mod_cast hq.ne'
    have hsmall : (((q : ℤ).natAbs) : ℝ) ≤ Real.exp (Real.sqrt L) := by
      simpa only [Int.natAbs_natCast] using hqW
    exact ⟨hn0, by simpa only [Int.natAbs_natCast] using
      typeII_rough_coprime_natAbs hn0 hqZ (hrough n hfn) hsmall⟩
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_rational_prime_M_properties (S Rmod : ℝ) (hS : 0 ≤ S) :
    ∀ᶠ L : ℝ in atTop, ∀ κ : ℝ, 0 ≤ κ → κ ≤ 1/50 → ∀ lo hi qRat : ℕ,
      0 < qRat → (qRat : ℝ) ≤ L^Rmod →
      (∀ n, ‖(typeIIRestrict (Ioc lo hi) (ambientPrimeTypeIIAlpha κ L S) n : ℂ)‖ ≤ 1) ∧
      ∀ n ∈ (Ioc lo hi).filter (fun n =>
        (typeIIRestrict (Ioc lo hi) (ambientPrimeTypeIIAlpha κ L S) n : ℂ) ≠ 0),
        0 < n ∧ n.Coprime qRat := by
  filter_upwards [eventually_balanced_typeII_coefficient_properties S hS,
    eventually_rpow_le_exp_sqrt Rmod] with L hL hmod
  intro κ hκ hκmax lo hi qRat hq hqR
  exact restricted_interval_rough_properties L lo hi _ hq (hqR.trans hmod)
    (fun n => (hL κ hκ hκmax n).1)
    (fun n hn => ((hL κ hκ hκmax n).2.2.2 hn).2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_rational_rough_M_properties {γ : ℝ} (hγ : 0 < γ) (Rmod : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ S a v : ℝ, ∀ lo hi qRat : ℕ,
      0 < qRat → (qRat : ℝ) ≤ L^Rmod →
      (∀ n, ‖(typeIIRestrict (Ioc lo hi) (ambientRoughIntervalTypeIIAlpha γ L S a v) n : ℂ)‖ ≤ 1) ∧
      ∀ n ∈ (Ioc lo hi).filter (fun n =>
        (typeIIRestrict (Ioc lo hi) (ambientRoughIntervalTypeIIAlpha γ L S a v) n : ℂ) ≠ 0),
        0 < n ∧ n.Coprime qRat := by
  filter_upwards [eventually_ambient_rough_interval_typeII_properties hγ,
    eventually_rpow_le_exp_sqrt Rmod] with L hL hmod
  intro S a v lo hi qRat hq hqR
  exact restricted_interval_rough_properties L lo hi _ hq (hqR.trans hmod)
    (fun n => (hL S a v n).1) (fun n hn => ((hL S a v n).2 hn).2)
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
namespace Bounty
section Energy
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ g, ∀ p : ↥(P g), NeZero p.val]
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (β : (g : Fin N) → ↥(P g) → ℝ) (V : Fin N → ℝ) (ρ : ℝ) (hV : ∀ g, V g ≠ 0)
  (ω : ∀ j, SharedActiveLabels (fun g => ↥(P g))
    (fun g => physicalFullSharedIndices (ell := ell) (C j g)) → PhysicalAuxLabels P (C j) → ℝ)
  (retention : Fin (n + 1) → ℝ)
  (S : Finset (PhysicalSelectedData P ell C)) (w : PhysicalSelectedData P ell C → ℂ)
end Energy
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Normalization
variable {I : Type*} {N J ell n : ℕ} {P : Fin N → Finset ℕ}
  [∀ a : PhysicalPrime P, NeZero a.2.val]
  (V : Fin N → ℝ) (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
  (hP : ∀ g a, a ∈ P g → Nat.Prime a)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
  (hk : ∀ t < n + 1, ∀ i ∈ patterns, ∀ g a, a ∈ P g → ¬ (a : ℤ) ∣ k t i)
  (b : PhysicalPrime P → ℝ)
  (hb : ∀ a, b a = 1 - (∑ j ∈ range (n + 2), (1 - physicalEndpointSchedule q (n + 1) j)) / a.2.val)
  (hb0 : ∀ a, b a ≠ 0)
include hP hdis hk hb hb0
end Normalization
end Bounty
end
section
open Finset MeasureTheory
open scoped Classical
namespace Bounty
section Fourier
variable {I : Type*} {N J ell : ℕ} {P : Fin N → Finset ℕ}
  (V : Fin N → ℝ) (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C i) → ℂ)
  (a : ℕ → PhysicalEdgeLabels P J ell patterns C)
  (L : ℕ → PhysicalMarkLists P J ell) (edges : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMemoryFourierWalkScalar (θ : ℝ) : ℂ :=
  ∏ j ∈ range edges,
    physicalMemoryLabeledScalar V patterns C (ζ (edges - 1 - j)) (K (edges - 1 - j))
      (a j) (L j) (L (j + 1)) *
    physicalReturnPhase θ (physicalBareStep C (k (edges - 1 - j)) (a j) (L j))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_memory_fourier_walk_scalar_eq (θ : ℝ) :
    physicalMemoryFourierWalkScalar V patterns C ζ k K a L edges θ =
      physicalMemoryWalkScalar V patterns C ζ K a L edges *
        physicalReturnPhase θ (physicalBareOffset C k a L edges edges) := by
  simp only [physicalMemoryFourierWalkScalar, prod_mul_distrib, physicalMemoryWalkScalar,
    physical_bare_offset_phase_eq_prod]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_memory_fourier_walk_scalar_continuous :
    Continuous (physicalMemoryFourierWalkScalar V patterns C ζ k K a L edges) := by
  simp_rw [show physicalMemoryFourierWalkScalar V patterns C ζ k K a L edges =
      (fun θ => physicalMemoryWalkScalar V patterns C ζ K a L edges *
        physicalReturnPhase θ (physicalBareOffset C k a L edges edges)) from
    funext (physical_memory_fourier_walk_scalar_eq V patterns C ζ k K a L edges)]
  exact continuous_const.mul (physicalReturnPhase_continuous _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_memory_fourier_return_integral (R : ℂ) :
    (∫ θ : ℝ in (0 : ℝ)..1, physicalMemoryFourierWalkScalar V patterns C ζ k K a L edges θ * R) =
      if physicalBareOffset C k a L edges edges = 0 then
        physicalMemoryWalkScalar V patterns C ζ K a L edges * R else 0 := by
  simp_rw [physical_memory_fourier_walk_scalar_eq]
  rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
    physicalReturnPhase_integral]
  split_ifs <;> simp
end Fourier
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Locality
variable {N J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (C : Fin n → Fin N → Finset (Fin J)) (k : Fin n → ℤ)
  (cut : ℕ → Fin N → Finset (Fin J)) (ζ : Fin n → ℝ)
  (K : ∀ j, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell → PhysicalAuxLabels P (C j) → ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_record_coefficient_local_phase
    (s : FullMixedLedgerState (fun g (p : ↥(P g)) => p.val) (M := fun _ => J + ell) B)
    (p : FiniteEventPath (fun i => PhysicalFullLedgerEvent C k (physicalSelectedFineTag n i))
      (fun i => physicalFullLedgerEventTarget C k (physicalSelectedFineTag n i))
      (List.range (4 * n + 1)) s) :
    physicalRecordCoefficient C cut ζ K
      (finiteEventPathObservations (fun i => PhysicalFullLedgerEvent C k (physicalSelectedFineTag n i))
        (fun i => physicalFullLedgerEventTarget C k (physicalSelectedFineTag n i))
        (physicalFullTraceObservation C k (physicalSelectedFineTag n) cut)
        (List.range (4 * n + 1)) s p) =
      finiteEventLocalPhase (fun i => PhysicalFullLedgerEvent C k (physicalSelectedFineTag n i))
        (fun i => physicalFullLedgerEventTarget C k (physicalSelectedFineTag n i))
        (fun i => physicalLocalCoefficientPhase C k cut ζ K (physicalSelectedFineTag n i))
        (List.range (4 * n + 1)) s p := by
  let E := fun i => PhysicalFullLedgerEvent (P := P) (ell := ell) (B := B) C k (physicalSelectedFineTag n i)
  let target := fun i => physicalFullLedgerEventTarget (P := P) (ell := ell) (B := B) C k (physicalSelectedFineTag n i)
  let observe := physicalFullTraceObservation (P := P) (ell := ell) (B := B) C k (physicalSelectedFineTag n) cut
  let r := finiteEventPathObservations E target observe (List.range (4 * n + 1)) s p
  let occ := finiteScheduleOccurrence E target (4 * n + 1) s p
  rw [finite_schedule_local_phase_product, four_step_sparse_product _ _
    (fun i hi => physical_local_coefficient_nonedge C k cut ζ K i.val hi _ _)]
  unfold physicalRecordCoefficient
  apply prod_congr rfl
  intro j _
  have hlen : r.length = 4 * n + 1 := by
    simp only [r, finite_event_path_observations_length, List.length_range]
  have h1 : 4 * j.val + 1 < r.length := by omega
  have h2 : 4 * j.val + 2 < r.length := by omega
  change (match r[4 * j.val + 1]?, r[4 * j.val + 2]? with
    | some a, some b => physicalObservedCoefficient C cut ζ K j b.2.1
        (fun g => (a.2.2.2 g).1) (fun g => (b.2.2.2 g).1)
    | _, _ => 0) = _
  rw [List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2]
  change physicalObservedCoefficient C cut ζ K j (r.get ⟨_, h2⟩).2.1
    (fun g => ((r.get ⟨_, h1⟩).2.2.2 g).1)
    (fun g => ((r.get ⟨_, h2⟩).2.2.2 g).1) = _
  rw [finite_schedule_observations_get E target observe _ s p ⟨_, by omega⟩,
    finite_schedule_observations_get E target observe _ s p ⟨_, by omega⟩]
  change physicalObservedCoefficient C cut ζ K j
    (physicalFullEventObservation C k (cut (4 * j.val + 2)) (cut (4 * j.val + 2 + 1))
      (physicalSelectedFineTag n (4 * j.val + 2)) (occ ⟨4 * j.val + 2, by omega⟩).1
      (occ ⟨4 * j.val + 2, by omega⟩).2)
    (fun g => ((target (4 * j.val + 1) (occ ⟨4 * j.val + 1, by omega⟩).1
      (occ ⟨4 * j.val + 1, by omega⟩).2).2 g).1)
    (fun g => ((target (4 * j.val + 2) (occ ⟨4 * j.val + 2, by omega⟩).1
      (occ ⟨4 * j.val + 2, by omega⟩).2).2 g).1) = _
  have hs := finite_schedule_source_after E target (4 * n + 1) s p
    (4 * j.val + 1) (by omega)
  change (occ ⟨4 * j.val + 2, by omega⟩).1 =
    target (4 * j.val + 1) (occ ⟨4 * j.val + 1, by omega⟩).1
      (occ ⟨4 * j.val + 1, by omega⟩).2 at hs
  rw [← hs]
  exact (physical_local_coefficient_edge_observation C k cut ζ K j _ _ _
    (physical_fine_tag_edge j) _ _).symm
end Locality
end Bounty
end
section
open Finset Filter
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def CandidateAmbientReplacement : Prop :=
  ∀ (c q : ℝ) (r : ℕ), 0<c → 0<r → 0≤q → q<1 →
    (11/5:ℝ)*(r:ℝ)*c=1 →
    ∀ (κ b : ℝ) (N : ℕ), 0<κ → κ≤1/50 → 0<b → b<1/2-κ → 0<N →
      ∃ S : ℝ, 0≤S ∧ ∃ J : ℕ, ∀ jStar : ℕ, J<jStar → ∀ᶠ L : ℝ in atTop,
        |ambientBuchstabMeshError (arithmeticProductWindow 1 (Real.exp L))
          (candidateCoefficient c L q r jStar) b (1/2-κ) κ L S N| ≤
            ((N:ℝ)+1)*candidateCoefficientWindowMass c L q r jStar*L^(-2:ℝ)
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Terminal
variable {S G I V K : Type} [Fintype S]
  {Ps : S → Finset ℕ} {P : G → Type}
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : G → ℕ}
  (shared : I → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : I → Type)
  (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J → SharedActiveLabels P (shared i) → A i → G → ℤ)
  (kbig : ∀ _k : K, ∀ i, SharedActiveLabels P (shared i) → A i → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedPlannedBigTerminal (ks : List (Option (V ⊕ K))) L
    (pl : PhysicalMixedSmallPlan (Ps := Ps) (J := J) (ell := ell) (I := I) ks) x
    (p : PhysicalMixedPlannedBigPath n shared B A Δ D ks L pl x) :=
  let C := fun key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K) => shared key.2.1
  let Ab := fun (key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K)) (_ : SharedActiveLabels P (C key)) => A key.2.1
  let Δb := fun key c a => Δ key.1 key.2.1 (physicalSharedPrefix key.2.2.1) c a
  let Db := fun key c a => D key.1 key.2.1 (physicalSharedPrefix key.2.2.1) c a
  finiteEventPathTerminal (FullPermutationMixedEvent n C B Ab Δb Db)
    (fullPermutationMixedEventTarget n C B Ab Δb Db)
    (physicalMixedBigSteps ks L pl) x p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_planned_big_terminal (ks : List (Option (V ⊕ K))) r L
    (pl : PhysicalMixedSmallPlan (Ps := Ps) (J := J) (ell := ell) (I := I) ks) x
    (p : PhysicalMixedPlannedBigPath n shared B A Δ D ks L pl x) :
    (finiteEventPathTerminal (PhysicalMixedWordEvent (ell := ell) n shared B A Δ D)
      (physicalMixedWordTarget n shared B A Δ D kbig) ks ((r, L), x)
      (physicalMixedPathPack n shared B A Δ D kbig ks r L x ⟨pl, p⟩)).2 =
    physicalMixedPlannedBigTerminal n shared B A Δ D ks L pl x p := by
  induction ks generalizing r L x with
  | nil => rfl
  | cons tag ks ih =>
    cases tag with
    | none =>
      rcases pl with ⟨σ, pl⟩
      rcases p with ⟨⟨τ⟩, p⟩
      exact ih _ _ _ _ _
    | some tag =>
      cases tag with
      | inl j =>
        rcases p with ⟨⟨e⟩, p⟩
        exact ih _ _ _ _ _
      | inr k =>
        rcases pl with ⟨⟨i, R⟩, pl⟩
        rcases p with ⟨⟨a, e⟩, p⟩
        exact ih _ _ _ _ _
end Terminal
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Weights
variable {S G I V K : Type} [Fintype S] [Fintype G] [DecidableEq G]
  {Ps : S → Finset ℕ} {P : G → Type}
  (n : ∀ g, P g → ℕ) {J ell : ℕ} {M : G → ℕ}
  (shared : I → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : I → Type)
  (Δ D : ∀ _k : K, ∀ i, PhysicalSharedLists Ps J → SharedActiveLabels P (shared i) → A i → G → ℤ)
  (kbig : ∀ _k : K, ∀ i, SharedActiveLabels P (shared i) → A i → ℤ)
  (ω : ∀ i, SharedActiveLabels P (shared i) → A i → ℝ)
  (μ : ∀ g, P g → ℝ) (qghost : V → ℝ) (ρ : ℝ) (Vb : G → ℝ)
  (Vs : S → ℝ) (qedge : K → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedPlannedBigWeight (ks : List (Option (V ⊕ K))) L
    (pl : PhysicalMixedSmallPlan (Ps := Ps) (J := J) (ell := ell) (I := I) ks) x
    (p : PhysicalMixedPlannedBigPath n shared B A Δ D ks L pl x) : ℝ :=
  let C := fun key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K) => shared key.2.1
  let Ab := fun (key : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := K)) (_ : SharedActiveLabels P (C key)) => A key.2.1
  let Δb := fun key c a => Δ key.1 key.2.1 (physicalSharedPrefix key.2.2.1) c a
  let Db := fun key c a => D key.1 key.2.1 (physicalSharedPrefix key.2.2.1) c a
  finiteEventPathWeight (FullPermutationMixedEvent n C B Ab Δb Db)
    (fullPermutationMixedEventTarget n C B Ab Δb Db)
    (fullPermutationMixedEventWeight n C B Ab Δb Db (fun key => ω key.2.1) μ qghost ρ Vb)
    (physicalMixedBigSteps ks L pl) x p
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalMixedPlanSmallFactor (ks : List (Option (V ⊕ K))) (r : PhysicalResidues Ps) L
    (pl : PhysicalMixedSmallPlan (Ps := Ps) (J := J) (ell := ell) (I := I) ks) x
    (p : PhysicalMixedPlannedBigPath n shared B A Δ D ks L pl x) : ℝ :=
  finiteEventPathWeight (PhysicalMixedWordEvent (ell := ell) n shared B A Δ D)
    (physicalMixedWordTarget n shared B A Δ D kbig)
    (physicalMixedSmallWeight n shared B A Δ D kbig Vs qedge) ks ((r, L), x)
    (physicalMixedPathPack n shared B A Δ D kbig ks r L x ⟨pl, p⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_planned_weight_factor (ks : List (Option (V ⊕ K))) r L
    (pl : PhysicalMixedSmallPlan (Ps := Ps) (J := J) (ell := ell) (I := I) ks) x
    (p : PhysicalMixedPlannedBigPath n shared B A Δ D ks L pl x) :
    finiteEventPathWeight (PhysicalMixedWordEvent (ell := ell) n shared B A Δ D)
      (physicalMixedWordTarget n shared B A Δ D kbig)
      (physicalMixedWordWeight n shared B A Δ D kbig ω μ qghost ρ Vb Vs qedge) ks ((r, L), x)
      (physicalMixedPathPack n shared B A Δ D kbig ks r L x ⟨pl, p⟩) =
    physicalMixedPlanSmallFactor n shared B A Δ D kbig Vs qedge ks r L pl x p *
    physicalMixedPlannedBigWeight n shared B A Δ D ω μ qghost ρ Vb ks L pl x p := by
  induction ks generalizing r L x with
  | nil => simp only [physicalMixedPlanSmallFactor, physicalMixedPlannedBigWeight, physicalMixedBigSteps, finiteEventPathWeight, mul_one]
  | cons tag ks ih =>
    cases tag with
    | none =>
      rcases pl with ⟨σ, pl⟩
      rcases p with ⟨⟨τ⟩, p⟩
      simp only [physicalMixedPlanSmallFactor, physicalMixedPlannedBigWeight,
        physicalMixedPathPack, physicalMixedBigSteps, finiteEventPathWeight,
        physicalMixedWordWeight, physicalMixedSmallWeight,
        fullPermutationMixedEventWeight] at ih ⊢
      erw [ih]
      ring_nf
      rfl
    | some tag =>
      cases tag with
      | inl j =>
        rcases p with ⟨⟨e⟩, p⟩
        simp only [physicalMixedPlanSmallFactor, physicalMixedPlannedBigWeight,
          physicalMixedPathPack, physicalMixedBigSteps, finiteEventPathWeight,
          physicalMixedWordWeight, physicalMixedSmallWeight,
          fullPermutationMixedEventWeight, fullMixedMemoryEventWeight] at ih ⊢
        erw [ih]
        ring_nf
        rfl
      | inr k =>
        rcases pl with ⟨⟨i, R⟩, pl⟩
        rcases p with ⟨⟨a, e⟩, p⟩
        simp only [physicalMixedPlanSmallFactor, physicalMixedPlannedBigWeight,
          physicalMixedPathPack, physicalMixedBigSteps, finiteEventPathWeight,
          fullPermutationMixedEventWeight, fullMixedMemoryEventWeight] at ih ⊢
        rw [physical_mixed_word_edge_weight_factor]
        erw [ih]
        dsimp only [physicalMixedWordTarget, physicalSmallBigTarget,
          physicalSmallBigFullTarget, fullPermutationMixedEventTarget, fullMixedMemoryEventTarget,
          fullActiveFixedAuxEvent, fullActiveEdgeEventTarget]
        ring
end Weights
end Bounty
end
section
open Finset
open scoped ComplexConjugate
namespace Bounty
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_residue_model_mixed_unrestricted
    {I : Type*} {N J ell n : ℕ} {P : Fin N → Finset ℕ}
    [∀ a : PhysicalPrime P, NeZero a.2.val]
    (groups : Finset (Fin N)) (V : Fin N → ℝ) (patterns : Finset I)
    (C : I → Fin N → Finset (Fin J)) (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
      PhysicalAuxLabels P (C i) → ℂ)
    (hV : ∀ g, 0 < V g)
    (hP : ∀ g a, a ∈ P g → Nat.Prime a)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (hk : ∀ t < n + 1, ∀ i ∈ patterns, ∀ g a, a ∈ P g → ¬ (a : ℤ) ∣ k t i)
    (b : PhysicalPrime P → ℝ)
    (hb : ∀ a : PhysicalPrime P, a.1 ∈ groups →
      b a = 1 - (∑ j ∈ range (n + 2), (1 - physicalEndpointSchedule q (n + 1) j)) / a.2.val)
    (hb0 : ∀ a : PhysicalPrime P, a.1 ∈ groups → b a ≠ 0)
    (B : ℕ) (hB : (physicalPrimeGroups P groups).card ≤ B) :
    letI : Fintype (PhysicalEdgeLabels P J ell patterns C) := inferInstance
    physicalRootResidueModel V patterns C q ζ k K n =
      (∏ a ∈ physicalPrimeGroups P groups, b a : ℝ) *
      ∑ r : PhysicalGroupResidues P groupsᶜ,
        (∏ a : ↥(physicalPrimeGroups P groupsᶜ), 1 / (a.val.2.val : ℝ)) *
        ∑ L : PhysicalMarkLists P J ell,
        ∑ p : Fin (n + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell,
        (if physicalBareOffset C k (finitePathLabels p) (finitePathMarks L p) (n + 1) (n + 1) = 0 then
        (((physicalStateMass (fun g : ↥groupsᶜ => V g.val) J ell *
          ∏ j ∈ range (n + 1), physicalCompletionMass (fun g : ↥groupsᶜ => V g.val)
            (fun g => C (finitePathLabels p j).2.2.1.val g.val) ell : ℝ) : ℂ) *
          physicalMemoryWalkScalar V patterns C ζ K (finitePathLabels p) (finitePathMarks L p) (n + 1) *
          physicalGroupFiniteVertexWeight groupsᶜ C q k L p r *
          physicalGroupFiniteCappedHistory groups C q k
            (fun a => ((a.2.val : ℝ) * b a)⁻¹) V B L p) else 0) := by
  let _ : Fintype (PhysicalEdgeLabels P J ell patterns C) := inferInstance
  unfold physicalRootResidueModel
  simp only [mul_sum]
  trans ∑ L : PhysicalMarkLists P J ell,
    ∑ p : Fin (n + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell,
      (∏ a ∈ physicalPrimeGroups P groups, b a : ℝ) *
      ∑ r : PhysicalGroupResidues P groupsᶜ,
        (∏ a : ↥(physicalPrimeGroups P groupsᶜ), 1 / (a.val.2.val : ℝ)) *
        (if physicalBareOffset C k (finitePathLabels p) (finitePathMarks L p) (n + 1) (n + 1) = 0 then
        (((physicalStateMass (fun g : ↥groupsᶜ => V g.val) J ell *
          ∏ j ∈ range (n + 1), physicalCompletionMass (fun g : ↥groupsᶜ => V g.val)
            (fun g => C (finitePathLabels p j).2.2.1.val g.val) ell : ℝ) : ℂ) *
          physicalMemoryWalkScalar V patterns C ζ K (finitePathLabels p) (finitePathMarks L p) (n + 1) *
          physicalGroupFiniteVertexWeight groupsᶜ C q k L p r *
          physicalGroupFiniteCappedHistory groups C q k
            (fun a => ((a.2.val : ℝ) * b a)⁻¹) V B L p) else 0)
  · apply sum_congr rfl
    intro L _
    apply sum_congr rfl
    intro p _
    have hkp : ∀ j : Fin (n + 1), ∀ g s,
        ¬ (((physicalPathSelectedEquiv patterns C (L, p)).2.2.1 j.castSucc g s).val : ℤ) ∣
          physicalPathSelectedMultiplier C k p j := by
      intro j g s
      exact hk (n - j.val) (by omega) (p j).1.2.2.1.val (p j).1.2.2.1.property g _
        ((physicalPathSelectedEquiv patterns C (L, p)).2.2.1 j.castSucc g s).property
    simpa only [mul_assoc] using physical_finite_root_term_mixed_unrestricted
      groups V patterns C q ζ k K L p hV hP hdis hkp b hb hb0 B hB
  · simp only [mul_sum]
    conv_lhs =>
      arg 2
      ext L
      rw [sum_comm]
    rw [sum_comm]
end Bounty
end
section
namespace Bounty
variable {S I V K : Type} {Ps : S → Finset ℕ} {J ell n : ℕ}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev PhysicalSmallSelectedArrays (Ps : S → Finset ℕ) (J ell n : ℕ) (I : Type) :=
  (Fin n → I) × (Fin (n + 1) → PhysicalMarkLists Ps J ell) ×
    (Fin n → PhysicalPermutations S J ell) × (Fin n → PhysicalPermutations S J ell)
end Bounty
end
end
