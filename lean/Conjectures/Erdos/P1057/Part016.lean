import Conjectures.Erdos.P1057.Part015

section
namespace Bounty
open scoped Topology BigOperators
section
open Finset Filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_candidate_full_mass_harmonic_upper {c q : ℝ} {r : ℕ}
    (hc : 0 < c) (hq : 0 ≤ q) (hr : 0 < r) :
    ∀ᶠ L : ℝ in atTop, ∀ jStar : ℕ, 0 < jStar →
      candidateFullOrdinaryWindowMass c L q r jStar ≤
        (512 * (Real.log 4 + 1) / c) * (Real.exp L / L) *
          candidateSmallPHarmonicMass c L q (16 * Real.exp L + 1) *
            candidateQRestHarmonicMass c L r jStar hr := by
  filter_upwards [eventually_candidate_free_prime_card_upper hc] with L hcount
  intro jStar hj
  rw [candidate_full_ordinary_window_split c L q r jStar hr hj]
  have h := indexed_free_prime_mass_upper
    (candidateFullPSet c L) (candidateQBand (c * L) 0) (candidatePWeight c L q)
    (orderedSlotProduct (candidateQRestChoices c L r jStar hr))
    ((r.factorial : ℝ)^(candidateQIndices c L).card) (Real.exp L)
    ((512 * (Real.log 4 + 1) / c) / L)
    (by positivity) (fun p _ => candidate_P_weight_nonneg c L hq p) ?_
  · rw [candidateFullPSet, candidate_small_P_weight_harmonic_sum,
      ← candidate_Q_rest_harmonic_eq_tuple_sum] at h
    exact h.trans_eq (by ring)
  · intro p hp y
    have hn : 0 < p * orderedSlotProduct (candidateQRestChoices c L r jStar hr) y :=
      Nat.pos_of_ne_zero (mul_ne_zero (candidate_full_P_set_nonzero hp)
        (candidate_Q_rest_product_nonzero c L r jStar hr y))
    have hnR : (0 : ℝ) < (p * orderedSlotProduct (candidateQRestChoices c L r jStar hr) y : ℕ) :=
      Nat.cast_pos.mpr hn
    convert hcount _ hnR using 1; ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_coefficient_window_mass_upper {c q : ℝ} {r : ℕ}
    (hc : 0 < c) (hq : 0 ≤ q) (hr : 0 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ L : ℝ in atTop, ∀ jStar : ℕ, 0 < jStar →
      candidateCoefficientWindowMass c L q r jStar ≤
        K * (Real.exp L / L) * candidateOneMarkedHarmonicMass c L q *
          candidateQHarmonicMass c L r jStar := by
  obtain ⟨V, hV, hrest⟩ := exists_candidate_Q_rest_harmonic_upper hc r hr
  let D : ℝ := 512 * (Real.log 4 + 1) / c
  have hD : 0 < D := by dsimp only [D]; positivity
  refine ⟨D * V, mul_pos hD hV, ?_⟩
  filter_upwards [eventually_candidate_full_mass_harmonic_upper hc hq hr, hrest,
    eventually_candidate_coefficient_full_convolution hc,
    eventually_gt_atTop (0 : ℝ)] with L hmass hrest hconv hL
  intro jStar hj
  have hsmall := candidate_small_P_harmonic_le_total (mul_nonneg hc.le hL.le) hq
    (16 * Real.exp L + 1)
  have hparts : candidateSmallPHarmonicMass c L q (16 * Real.exp L + 1) *
        candidateQRestHarmonicMass c L r jStar hr ≤
      candidateOneMarkedHarmonicMass c L q * (V * candidateQHarmonicMass c L r jStar) :=
    mul_le_mul hsmall (hrest jStar hj)
      (candidate_Q_rest_harmonic_nonneg c L r jStar hr)
      ((candidate_small_P_harmonic_nonneg c L q _ hq).trans hsmall)
  calc
    _ = candidateFullOrdinaryWindowMass c L q r jStar := hconv q r jStar
    _ ≤ D * (Real.exp L / L) * candidateSmallPHarmonicMass c L q (16 * Real.exp L + 1) *
        candidateQRestHarmonicMass c L r jStar hr := hmass jStar hj
    _ = (D * (Real.exp L / L)) *
        (candidateSmallPHarmonicMass c L q (16 * Real.exp L + 1) *
          candidateQRestHarmonicMass c L r jStar hr) := by ring
    _ ≤ (D * (Real.exp L / L)) *
        (candidateOneMarkedHarmonicMass c L q * (V * candidateQHarmonicMass c L r jStar)) :=
      mul_le_mul_of_nonneg_left hparts (by positivity)
    _ = _ := by ring
end
section
open Finset
open scoped Classical
section Events
variable {P : Type*} [Fintype P] [DecidableEq P] {R : P → Type*}
  [∀ p, AddGroup (R p)] [∀ p, DecidableEq (R p)] {a b : P → Bool}
end Events
end
section
open Finset
section Kernels
variable {I : Type*} [Fintype I] {R : I → Type*}
  [∀ p, Fintype (R p)] [∀ p, DecidableEq (R p)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [∀ p, Fintype (R p)] in
theorem ghost_phase_capped_visit_eq_of_card_le (a : I → Bool)
    (h : (p : I) → R p) (η β : I → ℝ) (cap : ℕ)
    (hc : Fintype.card I ≤ cap) (z w : (p : I) → GhostPhaseState (R p)) :
    ghostPhaseCappedVisit a h η β cap z w =
      ∏ p, ghostPhaseVisit (a p) (h p) (η p) (β p) (z p) (w p) := by
  have hz : (ghostPhasePendingSupport z).card ≤ cap := (card_le_univ _).trans hc
  exact if_pos hz
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_capped_edge_eq_of_card_le (atgt asrc : I → Bool)
    (htgt hsrc : (p : I) → R p) (β V : I → ℝ) (cap : ℕ)
    (hc : Fintype.card I ≤ cap) (z w : (p : I) → GhostPhaseState (R p)) :
    ghostPhaseCappedEdge atgt asrc htgt hsrc β V cap z w =
      ∏ p, ghostPhaseRunEdge (atgt p) (asrc p) (htgt p) (hsrc p)
        (β p) (V p) (z p) (w p) := by
  have hz : (ghostPhasePendingSupport z).card ≤ cap := (card_le_univ _).trans hc
  exact if_pos hz
end Kernels
section History
variable {I : Type*} [Fintype I] [DecidableEq I] {R : I → Type*}
  [∀ p, Fintype (R p)] [∀ p, DecidableEq (R p)]
  (a : I → ℕ → Bool) (h : (p : I) → ℕ → R p) (η : I → ℕ → ℝ)
  (β V : I → ℝ) (visitCap edgeCap : ℕ → ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_capped_history_eq_run_product
    (hv : ∀ j, Fintype.card I ≤ visitCap j)
    (he : ∀ j, Fintype.card I ≤ edgeCap j) (n : ℕ) :
    ghostPhaseCappedHistory a h η β V visitCap edgeCap n =
      ∏ p, ghostPhaseRunHistory (a p) (h p) (η p) (β p) (V p) n := by
  have hG (j : ℕ) (z w : (p : I) → GhostPhaseState (R p)) :
      ghostPhaseCappedVisit (fun p => a p j) (fun p => h p j)
        (fun p => η p j) β (visitCap j) z w =
      ∏ p, ghostPhaseVisit (a p j) (h p j) (η p j) (β p) (z p) (w p) :=
    ghost_phase_capped_visit_eq_of_card_le _ _ _ _ _ (hv j) z w
  have hE (j : ℕ) (z w : (p : I) → GhostPhaseState (R p)) :
      ghostPhaseCappedEdge (fun p => a p (j + 1)) (fun p => a p j)
        (fun p => h p (j + 1)) (fun p => h p j) β V (edgeCap j) z w =
      ∏ p, ghostPhaseRunEdge (a p (j + 1)) (a p j) (h p (j + 1)) (h p j)
        (β p) (V p) (z p) (w p) :=
    ghost_phase_capped_edge_eq_of_card_le _ _ _ _ _ _ _ (he j) z w
  unfold ghostPhaseCappedHistory finiteAlternatingPairing
  simp_rw [finite_alternating_action, hG, hE]
  exact alternating_tensor_pairing_factor
    (fun j p => ghostPhaseVisit (a p j) (h p j) (η p j) (β p))
    (fun j p => ghostPhaseRunEdge (a p (j + 1)) (a p j)
      (h p (j + 1)) (h p j) (β p) (V p))
    (fun p => ghostPhaseRunInitial (a p 0) (β p) (V p))
    (fun p => ghostPhaseTerminal (a p n)) n
variable [∀ p, AddGroup (R p)]
end History
end
section
open Finset
section Joint
variable {N : Nat} {P : Fin N → Type*} [∀ g, Fintype (P g)]
  [∀ g, DecidableEq (P g)] {R : (g : Fin N) → P g → Type*}
  [∀ g p, AddGroup (R g p)] [∀ g p, Fintype (R g p)]
  [∀ g p, DecidableEq (R g p)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def globalBirthJointCutRawRow
    {a b : (g : Fin N) → P g → Bool}
    (step : (g : Fin N) → GlobalBirthRawStep (R := R g) (a g) (b g))
    (inputCap outputCap : Nat) (G : GlobalBirthJointState R → ℂ) :
    GlobalBirthJointState R → ℂ :=
  globalBirthJointRawCutoff inputCap (globalBirthJointRawRow step outputCap G)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def globalBirthJointCutPhaseRow
    {a b : (g : Fin N) → P g → Bool}
    (step : (g : Fin N) → GlobalBirthRawStep (R := R g) (a g) (b g))
    (inputCap outputCap : Nat) (F : GlobalBirthJointPhase R → ℂ) :
    GlobalBirthJointPhase R → ℂ :=
  globalBirthJointPhaseCutoff inputCap (globalBirthJointPhaseRow step outputCap F)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_joint_cut_raw_row_intertwines
    {a b : (g : Fin N) → P g → Bool}
    (step : (g : Fin N) → GlobalBirthRawStep (R := R g) (a g) (b g))
    (inputCap outputCap : Nat)
    (G : GlobalBirthJointState R → ℂ) (F : GlobalBirthJointPhase R → ℂ)
    (hGF : ∀ s, GlobalBirthJointCoherent b s → G s = F (globalBirthJointReadout b s))
    (s : GlobalBirthJointState R) (hs : GlobalBirthJointCoherent a s) :
    globalBirthJointCutRawRow step inputCap outputCap G s =
      globalBirthJointCutPhaseRow step inputCap outputCap F (globalBirthJointReadout a s) :=
  global_birth_joint_cutoff_readout a inputCap _ _
    (fun t ht => global_birth_joint_raw_row_intertwines step outputCap G F hGF t ht) s hs
variable (a : Nat → (g : Fin N) → P g → Bool)
  (steps : (i : Nat) → (g : Fin N) → GlobalBirthRawStep (R := R g) (a i g) (a (i + 1) g))
  (cap : Nat → Nat)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def globalBirthJointRawHistory (n : Nat)
    (G : GlobalBirthJointState R → ℂ) : GlobalBirthJointState R → ℂ :=
  finiteRowComposition (S := fun _ => GlobalBirthJointState R)
    (fun i => globalBirthJointCutRawRow (steps i) (cap i) (cap (i + 1))) n G
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def globalBirthJointPhaseHistory (n : Nat)
    (F : GlobalBirthJointPhase R → ℂ) : GlobalBirthJointPhase R → ℂ :=
  finiteRowComposition (S := fun _ => GlobalBirthJointPhase R)
    (fun i => globalBirthJointCutPhaseRow (steps i) (cap i) (cap (i + 1))) n F
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_joint_raw_history_intertwines (n : Nat)
    (G : GlobalBirthJointState R → ℂ) (F : GlobalBirthJointPhase R → ℂ)
    (hGF : ∀ s, GlobalBirthJointCoherent (a n) s →
      G s = F (globalBirthJointReadout (a n) s))
    (s : GlobalBirthJointState R) (hs : GlobalBirthJointCoherent (a 0) s) :
    globalBirthJointRawHistory a steps cap n G s =
      globalBirthJointPhaseHistory a steps cap n F (globalBirthJointReadout (a 0) s) := by
  induction n generalizing G F with
  | zero => exact hGF s hs
  | succ n ih =>
      change globalBirthJointRawHistory a steps cap n
        (globalBirthJointCutRawRow (steps n) (cap n) (cap (n + 1)) G) s =
        globalBirthJointPhaseHistory a steps cap n
          (globalBirthJointCutPhaseRow (steps n) (cap n) (cap (n + 1)) F)
            (globalBirthJointReadout (a 0) s)
      apply ih
      intro t ht
      exact global_birth_joint_cut_raw_row_intertwines (steps n) (cap n) (cap (n + 1))
        G F hGF t ht
end Joint
end
section
open Finset
variable {G : Type*} [Fintype G]
  {P : G → Type*} [∀ g, Fintype (P g)]
  {R : (g : G) → P g → Type*}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def globalBirthFlattenPhase (z : (g : G) → (p : P g) → GhostPhaseState (R g p)) :
    (p : Σ g, P g) → GhostPhaseState (R p.1 p.2) :=
  fun p => z p.1 p.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_flatten_pending_support
    (z : (g : G) → (p : P g) → GhostPhaseState (R g p)) :
    ghostPhasePendingSupport (globalBirthFlattenPhase z) =
      univ.sigma (fun g => ghostPhasePendingSupport (z g)) := by
  classical
  ext p
  change (p ∈ univ.filter (fun i : Σ g, P g =>
    ∃ r, z i.1 i.2 = some (some (some r)))) ↔
      p ∈ univ.sigma (fun g => univ.filter (fun q : P g =>
        ∃ r, z g q = some (some (some r))))
  simp only [mem_filter, mem_sigma, mem_univ, true_and]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_flatten_pending_card
    (z : (g : G) → (p : P g) → GhostPhaseState (R g p)) :
    (ghostPhasePendingSupport (globalBirthFlattenPhase z)).card =
      ∑ g, (ghostPhasePendingSupport (z g)).card := by
  rw [global_birth_flatten_pending_support, card_sigma]
end
section
open Finset
open scoped Classical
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
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birth_ambient_cap_range {P : Type*} [Fintype P] [DecidableEq P] (retained cap : ℕ)
    (H : Finset P) (F : ∀ m, (Fin m → P) → ℂ) :
    (∑ m ∈ range (Fintype.card P + 1), ∑ f : Fin m → P,
      if Function.Injective f ∧ (∀ j, f j ∉ H) ∧ retained + m ≤ cap then F m f else 0) =
    ∑ m ∈ range (cap + 1), ∑ f : Fin m → P,
      if Function.Injective f ∧ (∀ j, f j ∉ H) ∧ retained + m ≤ cap then F m f else 0 := by
  have hp (m : ℕ) (hm : Fintype.card P < m) :
      (∑ f : Fin m → P,
        if Function.Injective f ∧ (∀ j, f j ∉ H) ∧ retained + m ≤ cap then F m f else 0) = 0 := by
    apply sum_eq_zero
    intro f _
    apply if_neg
    intro hf
    have hc : m ≤ Fintype.card P := by
      simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f hf.1
    omega
  have hb (m : ℕ) (hm : cap < m) :
      (∑ f : Fin m → P,
        if Function.Injective f ∧ (∀ j, f j ∉ H) ∧ retained + m ≤ cap then F m f else 0) = 0 := by
    apply sum_eq_zero
    intro f _
    apply if_neg
    intro hf
    have hc := hf.2.2
    omega
  by_cases h : Fintype.card P ≤ cap
  · apply sum_subset (range_mono (Nat.add_le_add_right h 1))
    intro m _ hm
    apply hp
    have := mt mem_range.mpr hm
    omega
  · symm
    apply sum_subset (range_mono (Nat.add_le_add_right (Nat.le_of_lt (Nat.lt_of_not_ge h)) 1))
    intro m _ hm
    apply hb
    have := mt mem_range.mpr hm
    omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem birth_ambient_cap_range_nested {P : Type*} [Fintype P] [DecidableEq P] (retained cap : ℕ)
    (H : Finset P)
    (F G : ∀ m, (Fin m → P) → ℂ) :
    (∑ m ∈ range (Fintype.card P + 1), ∑ f : Fin m → P,
      if Function.Injective f ∧ (∀ j, f j ∉ H) then
        F m f * (if retained + m ≤ cap then G m f else 0) else 0) =
    ∑ m ∈ range (cap + 1), ∑ f : Fin m → P,
      if Function.Injective f ∧ (∀ j, f j ∉ H) ∧ retained + m ≤ cap then F m f * G m f else 0 := by
  rw [← birth_ambient_cap_range retained cap H (fun m f => F m f * G m f)]
  apply sum_congr rfl
  intro m _
  apply sum_congr rfl
  intro f _
  split_ifs <;> simp_all
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def globalBirthGhostVisitCapRow {P : Type*} [Fintype P] [DecidableEq P]
    {R : P → Type*} [∀ p, DecidableEq (R p)] {N : ℕ}
    (h : (p : P) → R p) (β : P → ℝ) (η V ρ : ℝ) (cap : ℕ)
    (H : Finset P) (old : Fin N → Σ p, R p)
    (G : Finset P → FiniteOrderedTuple (Σ p, R p) → ℂ) : ℂ :=
  ∑ T ∈ (globalBirthVisitZeroIndices h old).powerset,
    ∑ m ∈ range (cap + 1), ∑ f : Fin m → P,
      if Function.Injective f ∧ (∀ j, f j ∉ H) ∧ (univ \ T).card + m ≤ cap then
        ((((-η / ρ) ^ T.card * ((1 - η) / ρ ^ 2) ^ (globalBirthVisitZeroIndices h old \ T).card) *
          ((-η * V / ρ) ^ m * (∏ j, β (f j) / V)) / (m.factorial : ℝ) : ℝ) : ℂ) *
          G (H ∪ univ.image f) (retainedBirthTuple old (univ \ T) (fun j => ⟨f j, h (f j)⟩))
      else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_ghost_visit_cap_range {P : Type*} [Fintype P] [DecidableEq P]
    {R : P → Type*} [∀ p, DecidableEq (R p)] {N : ℕ}
    (h : (p : P) → R p) (β : P → ℝ) (η V ρ : ℝ) (cap : ℕ)
    (H : Finset P) (old : Fin N → Σ p, R p)
    (G : Finset P → FiniteOrderedTuple (Σ p, R p) → ℂ) :
    globalBirthGhostVisitRawRow h β η V ρ cap H old G =
      globalBirthGhostVisitCapRow h β η V ρ cap H old G := by
  rw [global_birth_ghost_visit_eq_ambient_row]
  unfold globalBirthGhostVisitAmbientRow globalBirthGhostVisitCapRow
  apply sum_congr rfl
  intro T _
  exact birth_ambient_cap_range_nested (univ \ T).card cap H _ _
end
section
open Finset Classical
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev CoupledGhostEvent {G : Type*} {P Z : G → Type*} (t : G → ℕ) (B : ℕ)
    (s : ProductBoundedOrderedState P Z t B) :=
  ∀ g, BoundedGhostEvent (t g) B (s g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev CoupledGhostPhase {G : Type*} (P Z : G → Type*) (t : G → ℕ) (B : ℕ) :=
  ∀ s : ProductBoundedOrderedState P Z t B, CoupledGhostEvent t B s → ℂ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def coupledGhostOperator {G : Type*} [Fintype G]
    {P Z : G → Type*} [∀ g, Fintype (Z g)]
    (A D C ν : ∀ g, Z g → ℝ) (t : G → ℕ) (B : ℕ)
    (phase : CoupledGhostPhase P Z t B) (f : ProductBoundedOrderedState P Z t B → ℂ) :=
  finiteProductEventAction (fun g => BoundedGhostEvent (t g) B)
    (fun g => boundedGhostEventWeight (A g) (D g) (C g) (ν g) (t g) B)
    (fun g => boundedGhostEventTarget (t g) B) phase f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def coupledGhostCutoffOperator {G : Type*} [Fintype G]
    {P Z : G → Type*} [∀ g, Fintype (Z g)]
    (A D C ν : ∀ g, Z g → ℝ) (t : G → ℕ) (B : ℕ)
    (phase : CoupledGhostPhase P Z t B) (f : ProductBoundedOrderedState P Z t B → ℂ) :=
  productMemoryCutoff (coupledGhostOperator A D C ν t B phase (productMemoryCutoff f))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def coupledGhostJointEventTarget {G : Type*} {P Z : G → Type*}
    (t : G → ℕ) (B : ℕ) (s : ProductBoundedOrderedState P Z t B)
    (e : CoupledGhostEvent t B s) : ProductBoundedOrderedState P Z t B :=
  fun g => boundedGhostEventTarget (t g) B (s g) (e g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def coupledGhostJointEventWeight {G : Type*} [Fintype G]
    {P Z : G → Type*} (A D C ν : ∀ g, Z g → ℝ) (t : G → ℕ) (B : ℕ)
    (s : ProductBoundedOrderedState P Z t B) (e : CoupledGhostEvent t B s) : ℝ :=
  if productTotalMemory s ≤ B ∧ productTotalMemory (coupledGhostJointEventTarget t B s e) ≤ B
  then ∏ g, boundedGhostEventWeight (A g) (D g) (C g) (ν g) (t g) B (s g) (e g)
  else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coupled_ghost_one_eq_coordinate_action {G : Type*} [Fintype G] [DecidableEq G]
    {P Z : G → Type*} [∀ g, Fintype (P g)] [∀ g, Fintype (Z g)] [∀ g, DecidableEq (Z g)]
    (A D C ν : ∀ g, Z g → ℝ) (t : G → ℕ) (B : ℕ)
    (f : ProductBoundedOrderedState P Z t B → ℂ) :
    coupledGhostOperator A D C ν t B (fun _ _ => 1) f =
      finiteCoordinateFinsetAction
        (fun g => boundedOrderedGhostOperator (A g) (D g) (C g) (ν g) (t g) B) univ f := by
  let E := fun g => @BoundedGhostEvent (P g) (Z g) (t g) B
  let w := fun g => @boundedGhostEventWeight (P g) (Z g) (A g) (D g) (C g) (ν g) (t g) B
  let target := fun g => @boundedGhostEventTarget (P g) (Z g) (t g) B
  have hlocal : finiteLocalEventAction E w target =
      fun g => boundedOrderedGhostOperator (A g) (D g) (C g) (ν g) (t g) B := by
    funext g q s
    have h := bounded_ordered_ghost_eq_event_sum (A g) (D g) (C g) (ν g) (t g) B q s
    refine Eq.trans ?_ h.symm
    apply sum_congr
    · ext e
      simp only [mem_univ]
    · intro e _
      rfl
  have h := finite_product_event_eq_coordinate_action E w target f
  rw [hlocal] at h
  exact h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coupled_ghost_cutoff_one_eq_coordinate_action {G : Type*} [Fintype G] [DecidableEq G]
    {P Z : G → Type*} [∀ g, Fintype (P g)] [∀ g, Fintype (Z g)] [∀ g, DecidableEq (Z g)]
    (A D C ν : ∀ g, Z g → ℝ) (t : G → ℕ) (B : ℕ)
    (f : ProductBoundedOrderedState P Z t B → ℂ) :
    coupledGhostCutoffOperator A D C ν t B (fun _ _ => 1) f =
      productMemoryCutoff (finiteCoordinateFinsetAction
        (fun g => boundedOrderedGhostOperator (A g) (D g) (C g) (ν g) (t g) B)
        univ (productMemoryCutoff f)) := by
  unfold coupledGhostCutoffOperator
  rw [coupled_ghost_one_eq_coordinate_action]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coupled_ghost_norm_le_positive_re {G : Type*} [Fintype G]
    {P Z : G → Type*} [∀ g, Fintype (Z g)]
    (A D C ν : ∀ g, Z g → ℝ) (hA : ∀ g z, 0 ≤ A g z) (hν : ∀ g z, 0 ≤ ν g z)
    (t : G → ℕ) (B : ℕ) (phase : CoupledGhostPhase P Z t B)
    (hphase : ∀ s e, ‖phase s e‖ ≤ 1) (f : ProductBoundedOrderedState P Z t B → ℂ)
    (s : ProductBoundedOrderedState P Z t B) :
    ‖coupledGhostOperator A D C ν t B phase f s‖ ≤
      (coupledGhostOperator A (fun g z => |D g z|) (fun g z => |C g z|) ν t B
        (fun _ _ => 1) (complexNormEnvelope f) s).re := by
  have h := finite_product_event_norm_le_abs_positive_re
    (fun g => @BoundedGhostEvent (P g) (Z g) (t g) B)
    (fun g => boundedGhostEventWeight (A g) (D g) (C g) (ν g) (t g) B)
    (fun g => boundedGhostEventTarget (t g) B) phase hphase f s
  have habs : (fun g x e => |boundedGhostEventWeight (A g) (D g) (C g) (ν g) (t g) B x e|) =
      fun g => @boundedGhostEventWeight (P g) (Z g)
        (A g) (fun z => |D g z|) (fun z => |C g z|) (ν g) (t g) B := by
    funext g x e
    exact boundedGhostEventWeight_abs (A g) (D g) (C g) (ν g) (hA g) (hν g) (t g) B x e
  rw [habs] at h
  exact h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coupled_ghost_cutoff_norm_le_positive_re {G : Type*} [Fintype G]
    {P Z : G → Type*} [∀ g, Fintype (Z g)]
    (A D C ν : ∀ g, Z g → ℝ) (hA : ∀ g z, 0 ≤ A g z) (hν : ∀ g z, 0 ≤ ν g z)
    (t : G → ℕ) (B : ℕ) (phase : CoupledGhostPhase P Z t B)
    (hphase : ∀ s e, ‖phase s e‖ ≤ 1) (f : ProductBoundedOrderedState P Z t B → ℂ)
    (s : ProductBoundedOrderedState P Z t B) :
    ‖coupledGhostCutoffOperator A D C ν t B phase f s‖ ≤
      (coupledGhostCutoffOperator A (fun g z => |D g z|) (fun g z => |C g z|) ν t B
        (fun _ _ => 1) (complexNormEnvelope f) s).re := by
  have he : complexNormEnvelope (productMemoryCutoff f) =
      productMemoryCutoff (complexNormEnvelope f) := by
    funext x
    simp only [complexNormEnvelope, productMemoryCutoff]
    split_ifs
    · rfl
    · simp only [norm_zero, Complex.ofReal_zero]
  have h := coupled_ghost_norm_le_positive_re A D C ν hA hν t B phase hphase (productMemoryCutoff f) s
  rw [he] at h
  unfold coupledGhostCutoffOperator
  simp only [productMemoryCutoff]
  split_ifs
  · exact h
  · simp only [norm_zero, Complex.zero_re, le_refl]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coupled_ghost_cutoff_eq_joint_event_sum {G : Type*} [Fintype G]
    {P Z : G → Type*} [∀ g, Fintype (Z g)]
    (A D C ν : ∀ g, Z g → ℝ) (t : G → ℕ) (B : ℕ)
    (phase : CoupledGhostPhase P Z t B) (f : ProductBoundedOrderedState P Z t B → ℂ)
    (s : ProductBoundedOrderedState P Z t B) :
    coupledGhostCutoffOperator A D C ν t B phase f s =
      ∑ e : CoupledGhostEvent t B s, (coupledGhostJointEventWeight A D C ν t B s e : ℂ) *
        phase s e * f (coupledGhostJointEventTarget t B s e) := by
  unfold coupledGhostCutoffOperator coupledGhostOperator finiteProductEventAction productMemoryCutoff
  by_cases hs : productTotalMemory s ≤ B
  · rw [if_pos hs]
    apply sum_congr rfl
    intro e _
    by_cases ht : productTotalMemory (coupledGhostJointEventTarget t B s e) ≤ B
    · simp [coupledGhostJointEventWeight, hs, ht,
        show productTotalMemory (fun g => boundedGhostEventTarget (t g) B (s g) (e g)) ≤ B from ht]
      exact Or.inl rfl
    · simp [coupledGhostJointEventWeight, hs, ht,
        show ¬productTotalMemory (fun g => boundedGhostEventTarget (t g) B (s g) (e g)) ≤ B from ht]
  · simp [hs, coupledGhostJointEventWeight]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coupledGhostJointEventWeight_abs {G : Type*} [Fintype G]
    {P Z : G → Type*} (A D C ν : ∀ g, Z g → ℝ)
    (hA : ∀ g z, 0 ≤ A g z) (hν : ∀ g z, 0 ≤ ν g z)
    (t : G → ℕ) (B : ℕ) (s : ProductBoundedOrderedState P Z t B)
    (e : CoupledGhostEvent t B s) :
    |coupledGhostJointEventWeight A D C ν t B s e| =
      coupledGhostJointEventWeight A (fun g z => |D g z|) (fun g z => |C g z|) ν t B s e := by
  unfold coupledGhostJointEventWeight
  split_ifs
  · rw [abs_prod]
    apply prod_congr rfl
    intro g _
    exact boundedGhostEventWeight_abs (A g) (D g) (C g) (ν g) (hA g) (hν g) (t g) B (s g) (e g)
  · exact abs_zero
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_tuple_cell_correlation_bound (hZ : PrimitiveZeroFreeHalfPlane) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q r : ℕ), 0 < q → 0 < r →
      ∀ (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r),
      χ.IsPrimitive → ψ.IsPrimitive →
      (⟨q, χ⟩ : (n : ℕ) × DirichletCharacter ℂ n) ≠ ⟨r, ψ⟩ →
      ∀ {I : Type*} [Fintype I] [DecidableEq I],
      ∀ (P : I → Finset ℕ) (V : I → ℝ) (i : I),
      (∀ j, 0 < V j) → (∀ j p, p ∈ P j → 0 < p) →
      (∀ j, ∑ p ∈ P j, 1 / (p : ℝ) = V j) →
      ∀ a b : ℝ, P i = primeBand a b → 2 ≤ a → 0 ≤ b →
      ∀ U W : ℝ, 0 ≤ U → 0 ≤ W →
        ‖∑ x : (∀ j, P j), (finiteProductWeight (physicalLabelLaw V) x : ℂ) *
          (if U < ((∏ j, (x j).val : ℕ) : ℝ) ∧ ((∏ j, (x j).val : ℕ) : ℝ) ≤ W
          then χ ((∏ j, (x j).val : ℕ) : ZMod q) *
            star (ψ ((∏ j, (x j).val : ℕ) : ZMod r)) else 0)‖ ≤
            (C / V i) * a ^ (-(1 : ℝ) / 32) * (1 + Real.log (q * r : ℕ) / Real.log a) := by
  obtain ⟨C, hC, hbound⟩ := prime_tuple_cell_bound_of_zero_free hZ
  refine ⟨C, hC, ?_⟩
  intro q r hq hr χ ψ hχ hψ hne I _ _ P V i hV hp hmass a b hPi ha hb U W hU hW
  have hn := primitive_product_level_mul_star_ne_one χ ψ hq hr hχ hψ hne
  have h := hbound (q * r) (Nat.mul_pos hq hr)
    (χ.changeLevel (Nat.dvd_mul_right q r) * star (ψ.changeLevel (Nat.dvd_mul_left r q)))
    hn P V i hV hp hmass a b hPi ha hb U W hU hW
  simpa only [product_level_mul_star_nat_apply] using h
end
section
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem weighted_product_rational_bilinear_bound
    {X Y : Type*} [Fintype X] [Fintype Y]
    (π : X → ℕ) (τ : Y → ℕ) (a N : ℕ) (A : ℤ) (V : ℕ)
    (hπrange : ∀ x, a ≤ π x ∧ π x < a + N)
    (hτrange : ∀ y, A ≤ (τ y : ℤ) ∧ (τ y : ℤ) ≤ A + (V : ℤ))
    (μ : X → ℝ) (ν : Y → ℝ) (hμ : ∀ x, 0 ≤ μ x) (hν : ∀ y, 0 ≤ ν y)
    (f : X → ℂ) (g : Y → ℂ)
    {C D P Q : ℝ} (hC : 0 ≤ C) (hD : 0 ≤ D) (hP : 0 < P) (hQ : 0 < Q)
    (hπ : ∀ x, P ≤ (π x : ℝ)) (hτ : ∀ y, Q ≤ (τ y : ℝ))
    (hμatom : ∀ m : ℕ,
      (∑ x ∈ Finset.univ.filter (fun x => π x = m), μ x) ≤ C / (m : ℝ))
    (hνatom : ∀ m : ℕ,
      (∑ y ∈ Finset.univ.filter (fun y => τ y = m), ν y) ≤ D / (m : ℝ))
    {u : ℤ} {r : ℕ} (hr : 0 < r) (hcop : (r : ℤ).gcd u = 1)
    {β : ℝ} (hβ : |β| ≤ 1 / (r : ℝ) ^ 2) :
    ‖∑ x, ∑ y, ((μ x : ℂ) * f x) * ((ν y : ℂ) * g y) *
      (Complex.exp (Complex.I * (2 * Real.pi *
        (((u : ℝ) / r + β) * τ y) : ℝ))) ^ (π x)‖ ^ 2 ≤
      ((1 + 3 * (V : ℝ) / r) *
        (2 * (N : ℝ) + 2 * (r : ℝ) * (1 + Real.log r))) *
          ((C / P) * ∑ x, μ x * ‖f x‖ ^ 2) *
          ((D / Q) * ∑ y, ν y * ‖g y‖ ^ 2) := by
  let ρ : X → Fin N := fun x => ⟨π x - a, by obtain ⟨hlo, hhi⟩ := hπrange x; omega⟩
  have hρ : ∀ x, a + (ρ x).val = π x := by
    intro x
    obtain ⟨hlo, hhi⟩ := hπrange x
    dsimp only [ρ]
    omega
  let I := ↥(Finset.univ.image τ)
  let σ : Y → I := fun y => ⟨τ y, Finset.mem_image.mpr ⟨y, Finset.mem_univ y, rfl⟩⟩
  have hI : Function.Injective (fun i : I => i.val) := fun _ _ h => Subtype.ext h
  have hIr : ∀ i : I, A ≤ (i.val : ℤ) ∧ (i.val : ℤ) ≤ A + (V : ℤ) := by
    intro i
    obtain ⟨y, hy, he⟩ := Finset.mem_image.mp i.property
    simpa only [he] using hτrange y
  have hπ' : ∀ x, P ≤ (a + (ρ x).val : ℕ) := by
    intro x
    simpa only [hρ] using hπ x
  have hμ' : ∀ m : ℕ,
      (∑ x ∈ Finset.univ.filter (fun x => a + (ρ x).val = m), μ x) ≤ C / (m : ℝ) := by
    intro m
    simpa only [hρ] using hμatom m
  have hb := weighted_indexed_rational_bilinear_bound a N ρ σ (fun i : I => i.val)
    hI A V hIr μ ν hμ hν f g hC hD hP hQ hπ' hτ hμ' hνatom hr hcop hβ
  simpa only [hρ] using hb
end
section
open Filter
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_candidate_coefficient_window_mass_comparison {c q : ℝ} {r : ℕ}
    (hc : 0 < c) (hr : 0 < r) (hq0 : 0 ≤ q) (hq1 : q < 1)
    (hcenter : (11/5 : ℝ) * (r : ℝ) * c = 1) :
    ∃ Klo Khi : ℝ, 0 < Klo ∧ 0 < Khi ∧ ∃ J : ℕ,
      ∀ᶠ L : ℝ in atTop, ∀ jStar : ℕ, J < jStar →
        Klo * (Real.exp L / L) * candidateOneMarkedHarmonicMass c L q *
          candidateQHarmonicMass c L r jStar ≤ candidateCoefficientWindowMass c L q r jStar ∧
        candidateCoefficientWindowMass c L q r jStar ≤
          Khi * (Real.exp L / L) * candidateOneMarkedHarmonicMass c L q *
            candidateQHarmonicMass c L r jStar := by
  obtain ⟨Klo, hlo, J, hlower⟩ :=
    exists_candidate_coefficient_window_mass_lower hc hr hq0 hq1 hcenter
  obtain ⟨Khi, hhi, hupper⟩ := exists_candidate_coefficient_window_mass_upper hc hq0 hr
  refine ⟨Klo, Khi, hlo, hhi, J, ?_⟩
  filter_upwards [hlower, hupper] with L hloL hhiL
  intro jStar hj
  exact ⟨hloL jStar hj, hhiL jStar (lt_of_le_of_lt (Nat.zero_le J) hj)⟩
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
section Single
variable {P : Type*} [Fintype P] [DecidableEq P] {R : P → Type*}
  [∀ p, AddGroup (R p)] [∀ p, Fintype (R p)] [∀ p, DecidableEq (R p)]
end Single
section Joint
variable {N : Nat} {P : Fin N → Type*} [∀ g, Fintype (P g)]
  [∀ g, DecidableEq (P g)] {R : (g : Fin N) → P g → Type*}
  [∀ g p, AddGroup (R g p)] [∀ g p, Fintype (R g p)]
  [∀ g p, DecidableEq (R g p)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def globalBirthJointKernel
    {a b : (g : Fin N) → P g → Bool}
    (step : (g : Fin N) → GlobalBirthRawStep (R := R g) (a g) (b g))
    (cap : Nat) (z w : GlobalBirthJointPhase R) : ℂ :=
  if globalBirthJointPending z ≤ cap then ∏ g, globalBirthRawStepKernel (step g) (z g) (w g)
  else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_joint_phase_row_eq
    {a b : (g : Fin N) → P g → Bool}
    (step : (g : Fin N) → GlobalBirthRawStep (R := R g) (a g) (b g))
    (cap : Nat) (F : GlobalBirthJointPhase R → ℂ) (w : GlobalBirthJointPhase R) :
    globalBirthJointPhaseRow step cap F w = ∑ z, globalBirthJointKernel step cap z w * F z := by
  classical
  unfold globalBirthJointPhaseRow
  have hrow : (fun g => globalBirthRawStepPhaseRow (step g)) =
      (fun g G v => ∑ z, globalBirthRawStepKernel (step g) z v * G z) := by
    funext g G v
    exact global_birth_raw_step_phase_row_eq (step g) G v
  rw [hrow, fin_tensor_row_kernel]
  apply sum_congr rfl
  intro z _
  unfold globalBirthJointPhaseCutoff globalBirthJointKernel
  split_ifs <;> simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def globalBirthJointCutKernel
    {a b : (g : Fin N) → P g → Bool}
    (step : (g : Fin N) → GlobalBirthRawStep (R := R g) (a g) (b g))
    (inputCap outputCap : Nat) (z w : GlobalBirthJointPhase R) : ℂ :=
  if globalBirthJointPending w ≤ inputCap then globalBirthJointKernel step outputCap z w else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_joint_cut_phase_row_eq
    {a b : (g : Fin N) → P g → Bool}
    (step : (g : Fin N) → GlobalBirthRawStep (R := R g) (a g) (b g))
    (inputCap outputCap : Nat) (F : GlobalBirthJointPhase R → ℂ) (w : GlobalBirthJointPhase R) :
    globalBirthJointCutPhaseRow step inputCap outputCap F w =
      ∑ z, globalBirthJointCutKernel step inputCap outputCap z w * F z := by
  classical
  unfold globalBirthJointCutPhaseRow globalBirthJointPhaseCutoff globalBirthJointCutKernel
  split_ifs with hw
  · exact global_birth_joint_phase_row_eq step outputCap F w
  · simp only [zero_mul, sum_const_zero]
end Joint
end
section
open Finset
open scoped Classical
section Boundary
variable {N : ℕ} {P : Fin N → Type*} [∀ g, Fintype (P g)]
  [∀ g, DecidableEq (P g)] {R : (g : Fin N) → P g → Type*}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def globalBirthJointInitial (a : (g : Fin N) → P g → Bool) : GlobalBirthJointState R :=
  fun g => (ghostPhaseActivitySupport (a g), globalBirthEmptyMemory)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_joint_initial_coherent (a : (g : Fin N) → P g → Bool) :
    GlobalBirthJointCoherent a (globalBirthJointInitial (R := R) a) :=
  fun g => global_birth_empty_memory_coherent (ghostPhaseActivitySupport (a g))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_joint_initial_readout (a : (g : Fin N) → P g → Bool) :
    globalBirthJointReadout a (globalBirthJointInitial (R := R) a) =
      fun g p => if a g p then none else some none := by
  funext g
  exact global_birth_initial_phase (a g)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_joint_terminal_tensor (a : (g : Fin N) → P g → Bool)
    (s : GlobalBirthJointState R) (hs : GlobalBirthJointCoherent a s) :
    (∏ g, ∏ p, ghostPhaseTerminal (a g p) (globalBirthJointReadout a s g p)) =
      if ∀ g, (s g).2.1 = 0 then 1 else 0 := by
  have he (g : Fin N) : (∏ p, ghostPhaseTerminal (a g p)
      (globalBirthJointReadout a s g p)) = if (s g).2.1 = 0 then 1 else 0 :=
    global_birth_coherent_terminal_tensor (a g) (s g).1 (s g).2 (hs g)
  simp_rw [he]
  by_cases h : ∀ g, (s g).2.1 = 0
  · simp only [h, if_pos, prod_const_one, implies_true]
  · rw [if_neg h]
    obtain ⟨g, hg⟩ := not_forall.mp h
    exact prod_eq_zero (mem_univ g) (if_neg hg)
variable [∀ g p, AddGroup (R g p)] [∀ g p, Fintype (R g p)]
  [∀ g p, DecidableEq (R g p)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_joint_raw_history_empty_boundary
    (a : ℕ → (g : Fin N) → P g → Bool)
    (steps : (i : ℕ) → (g : Fin N) → GlobalBirthRawStep (R := R g) (a i g) (a (i + 1) g))
    (cap : ℕ → ℕ) (n : ℕ) :
    globalBirthJointRawHistory a steps cap n
      (fun s => if ∀ g, (s g).2.1 = 0 then 1 else 0) (globalBirthJointInitial (a 0)) =
      globalBirthJointPhaseHistory a steps cap n
        (fun z => ((∏ g, ∏ p, ghostPhaseTerminal (a n g p) (z g p) : ℝ) : ℂ))
        (fun g p => if a 0 g p then none else some none) := by
  have he := global_birth_joint_raw_history_intertwines a steps cap n
    (fun s => if ∀ g, (s g).2.1 = 0 then (1 : ℂ) else 0)
    (fun z => ((∏ g, ∏ p, ghostPhaseTerminal (a n g p) (z g p) : ℝ) : ℂ))
    (by
      intro s hs
      rw [global_birth_joint_terminal_tensor (a n) s hs]
      split_ifs <;> rfl)
    (globalBirthJointInitial (a 0)) (global_birth_joint_initial_coherent (a 0))
  rw [global_birth_joint_initial_readout] at he
  exact he
end Boundary
end
section
open Finset
section PhysicalPath
variable {G : Type*} [Fintype G] {P : G → Finset ℕ} {J ell n : ℕ}
  (C : Fin n → G → Finset (Fin J)) (aux : ∀ j, PhysicalAuxLabels P (C j))
  (k : Fin n → ℤ) (x : Fin (n + 1) → PhysicalState P J ell)
  (σ τ : Fin n → PhysicalPermutations G J ell)
  (hadm : ∀ j : Fin n, physicalAdmissible (C j) (aux j) (k j)
    (physicalPermutationEquiv (σ j) (x j.castSucc))
    (physicalPermutationEquiv (τ j) (x j.succ)))
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h))) (g : G)
  (hk : ∀ j : Fin n, ∀ s, ¬ (((x j.castSucc).2.val g s).val : ℤ) ∣ k j)
  (β : ↥(P g) → ℝ) (η : Fin (n + 1) → ℝ) (V ρ : ℝ) (hV : V ≠ 0) (cap : ℕ)
variable [∀ p : ↥(P g), NeZero p.val]
end PhysicalPath
end
section
open Finset Classical
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalAbsoluteBoundedGhostOperator {P : Type*} [Fintype P]
    (n : P → ℕ) [∀ p, NeZero (n p)] (μ : P → ℝ) (q ρ V : ℝ) (t B : ℕ) :=
  boundedOrderedGhostOperator (P := P) (physicalGhostRetention n q ρ)
    (fun z => |physicalGhostTermination n q ρ z|)
    (fun z => |physicalGhostBirth n q ρ V z|) (unrestrictedResidueWeight μ) t B
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_bounded_ghost_absolute_energy_le_uniform {P : Type*} [Fintype P]
    (n : P → ℕ) [∀ p, NeZero (n p)] (μ : P → ℝ)
    (q ρ V v vmax : ℝ) (t B : ℕ) (hμ : ∀ p, 0 < μ p)
    (hmass : ∑ p, μ p ≤ 2) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (hρ : 0 < ρ) (hV : 0 ≤ V) (hVmax : V ≤ vmax) (hv : 0 < v)
    (hD : q / ρ ^ 2 + ((1 - q) / ρ) / v ≤ 1)
    (hC : q / ρ ^ 2 + ((1 - q) * V / ρ) / v ≤ 1)
    (f : BoundedOrderedState P (UnrestrictedResidueParticle n) t B → ℂ)
    (hf : BoundedOrderedSymmetric f) :
    finiteWeightedEnergy (boundedOrderedStateWeight μ (unrestrictedResidueWeight μ))
      (physicalAbsoluteBoundedGhostOperator n μ q ρ V t B f) ≤
      physicalGhostUniformEnergyBound ρ vmax v *
        finiteWeightedEnergy (boundedOrderedStateWeight μ (unrestrictedResidueWeight μ)) f := by
  have hη : 0 ≤ 1 - q := sub_nonneg.mpr hq1
  have hD0 : 0 ≤ (1 - q) / ρ := div_nonneg hη hρ.le
  have hC0 : 0 ≤ (1 - q) * V / ρ := div_nonneg (mul_nonneg hη hV) hρ.le
  have hA' (z : UnrestrictedResidueParticle n) : 0 ≤ physicalGhostRetention n q ρ z := by
    unfold physicalGhostRetention
    split_ifs
    · exact div_nonneg hq0 (sq_nonneg ρ)
    · exact zero_le_one
  have hD' (z : UnrestrictedResidueParticle n) :
      physicalGhostRetention n q ρ z + abs (abs (physicalGhostTermination n q ρ z)) / v ≤ 1 := by
    by_cases hz : unrestrictedResidueHit z
    · simpa [physicalGhostRetention, physicalGhostTermination, hz, abs_of_nonneg hD0] using hD
    · simp [physicalGhostRetention, physicalGhostTermination, hz]
  have hC' (z : UnrestrictedResidueParticle n) :
      physicalGhostRetention n q ρ z + abs (abs (physicalGhostBirth n q ρ V z)) / v ≤ 1 := by
    by_cases hz : unrestrictedResidueHit z
    · simpa [physicalGhostRetention, physicalGhostBirth, hz, abs_of_nonneg hC0] using hC
    · simp [physicalGhostRetention, physicalGhostBirth, hz]
  have h := bounded_ordered_ghost_energy_le μ (physicalGhostRetention n q ρ)
    (fun z => |physicalGhostTermination n q ρ z|) (fun z => |physicalGhostBirth n q ρ V z|)
    (unrestrictedResidueWeight μ) (fun _ => v) t B
    (fun p => (hμ p).le) hA' (fun z => hμ z.1) (fun _ => hv) hD' hC' f hf
  simp only [abs_abs] at h
  rw [physical_ghost_exponent_eq n μ q ρ V v hq1 hρ.le hV] at h
  have hη1 : 1 - q ≤ 1 := sub_le_self _ hq0
  have hAV : (1 - q) * V ≤ vmax := by
    have hAV' : (1 - q) * V ≤ V := by
      simpa only [one_mul] using mul_le_mul_of_nonneg_right hη1 hV
    exact hAV'.trans hVmax
  have hcoeff : (1 - q) * V / ρ + (1 - q) / ρ ≤ (vmax + 1) / ρ := by
    rw [add_div]
    exact add_le_add (div_le_div_of_nonneg_right hAV hρ.le)
      (div_le_div_of_nonneg_right hη1 hρ.le)
  have he : ((1 - q) * V / ρ + (1 - q) / ρ) * v * (∑ p, μ p) ≤
      2 * (vmax + 1) * v / ρ := by
    calc
      _ ≤ ((1 - q) * V / ρ + (1 - q) / ρ) * v * 2 :=
        mul_le_mul_of_nonneg_left hmass (mul_nonneg (add_nonneg hC0 hD0) hv.le)
      _ ≤ ((vmax + 1) / ρ) * v * 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff hv.le) (by norm_num)
      _ = _ := by ring
  exact h.trans (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr he)
    (sum_nonneg fun s _ => mul_nonneg
      (boundedOrderedStateWeight_nonneg μ (unrestrictedResidueWeight μ)
        (fun p => (hμ p).le) (fun z => (hμ z.1).le) s) (sq_nonneg _)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalAbsoluteGhostProductOperator
    {G : Type*} [DecidableEq G] {P : G → Type*} [∀ g, Fintype (P g)]
    (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)] (μ : ∀ g, P g → ℝ)
    (q ρ : ℝ) (V : G → ℝ) (t : G → ℕ) (B : ℕ) (groups : Finset G) :=
  finiteCoordinateFinsetAction
    (fun g => physicalAbsoluteBoundedGhostOperator (n g) (μ g) q ρ (V g) (t g) B) groups
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalAbsoluteGhostCutoffProductOperator
    {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Type*} [∀ g, Fintype (P g)]
    (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)] (μ : ∀ g, P g → ℝ)
    (q ρ : ℝ) (V : G → ℝ) (t : G → ℕ) (B : ℕ) (groups : Finset G)
    (f : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t B → ℂ) :=
  productMemoryCutoff
    (physicalAbsoluteGhostProductOperator n μ q ρ V t B groups (productMemoryCutoff f))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_ghost_absolute_cutoff_product_energy_le
    {G : Type*} [Fintype G] [DecidableEq G]
    {P : G → Type*} [∀ g, Fintype (P g)]
    (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)] (μ : ∀ g, P g → ℝ)
    (q ρ : ℝ) (V : G → ℝ) (v vmax : ℝ) (t : G → ℕ) (B : ℕ)
    (hμ : ∀ g p, 0 < μ g p) (hmass : ∀ g, ∑ p, μ g p ≤ 2)
    (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hρ : 0 < ρ)
    (hV : ∀ g, 0 ≤ V g) (hVmax : ∀ g, V g ≤ vmax) (hv : 0 < v)
    (hD : q / ρ ^ 2 + ((1 - q) / ρ) / v ≤ 1)
    (hC : ∀ g, q / ρ ^ 2 + ((1 - q) * V g / ρ) / v ≤ 1)
    (groups : Finset G)
    (f : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t B → ℂ)
    (hf : ProductMemorySymmetric f) :
    finiteWeightedEnergy (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
      (physicalAbsoluteGhostCutoffProductOperator n μ q ρ V t B groups f) ≤
    physicalGhostUniformEnergyBound ρ vmax v ^ groups.card *
      finiteWeightedEnergy (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g))) f := by
  have hlocal (g : G) (h : BoundedOrderedState (P g)
      (UnrestrictedResidueParticle (n g)) (t g) B → ℂ) (hh : BoundedOrderedSymmetric h) :=
    physical_bounded_ghost_absolute_energy_le_uniform (n g) (μ g) q ρ (V g) v vmax (t g) B
      (hμ g) (hmass g) hq0 hq1 hρ (hV g) (hVmax g) hv hD (hC g) h hh
  have h := product_symmetric_cutoff_sandwich_energy_le μ
    (fun g => unrestrictedResidueWeight (μ g))
    (fun g p => (hμ g p).le) (fun g z => (hμ g z.1).le)
    (fun g => physicalAbsoluteBoundedGhostOperator (n g) (μ g) q ρ (V g) (t g) B)
    (fun _ => physicalGhostUniformEnergyBound ρ vmax v)
    (fun _ => (Real.exp_pos _).le) hlocal groups f hf
  simpa only [prod_const, physicalAbsoluteGhostCutoffProductOperator,
    physicalAbsoluteGhostProductOperator, finiteWeightedEnergy] using h
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem coupled_ghost_cutoff_one_symmetric {G : Type*} [Fintype G] [DecidableEq G]
    {P Z : G → Type*} [∀ g, Fintype (P g)] [∀ g, Fintype (Z g)] [∀ g, DecidableEq (Z g)]
    (A D C ν : ∀ g, Z g → ℝ) (t : G → ℕ) (B : ℕ)
    (f : ProductBoundedOrderedState P Z t B → ℂ) (hf : ProductMemorySymmetric f) :
    ProductMemorySymmetric (coupledGhostCutoffOperator A D C ν t B (fun _ _ => 1) f) := by
  rw [coupled_ghost_cutoff_one_eq_coordinate_action]
  apply product_memory_cutoff_sandwich_symmetric
  · intro g h hh
    exact bounded_ordered_ghost_symmetric (A g) (D g) (C g) (ν g) (t g) B h hh
  · exact hf
end
section
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def upperLogCell (h z : ℝ) : ℤ := ⌈z / h⌉
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem upper_log_cell_eq_iff {h : ℝ} (hh : 0 < h) (z : ℝ) (d : ℤ) :
    upperLogCell h z = d ↔ ((d : ℝ) - 1) * h < z ∧ z ≤ (d : ℝ) * h := by
  rw [upperLogCell, Int.ceil_eq_iff, lt_div_iff₀ hh, div_le_iff₀ hh]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem upper_log_cell_nat_eq_iff {h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 0 < n) (d : ℤ) :
    upperLogCell h (Real.log n) = d ↔
      Real.exp (((d : ℝ) - 1) * h) < (n : ℝ) ∧ (n : ℝ) ≤ Real.exp ((d : ℝ) * h) := by
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  rw [upper_log_cell_eq_iff hh, Real.lt_log_iff_exp_lt hnR, Real.log_le_iff_le_exp hnR]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem upper_log_cell_distance_lt {h x y : ℝ} (hh : 0 < h)
    (heq : upperLogCell h x = upperLogCell h y) : |x - y| < h := by
  let d := upperLogCell h y
  have hx := (upper_log_cell_eq_iff hh x d).mp heq
  have hy := (upper_log_cell_eq_iff hh y d).mp rfl
  rw [abs_lt]
  constructor <;> nlinarith
end
section
open Finset
variable {N : Nat} {P : Fin N → Type*} [∀ g, Fintype (P g)]
  [∀ g, DecidableEq (P g)] {R : (g : Fin N) → P g → Type*}
  [∀ g p, AddGroup (R g p)] [∀ g p, Fintype (R g p)]
  [∀ g p, DecidableEq (R g p)]
  (a : Nat → (g : Fin N) → P g → Bool)
  (steps : (i : Nat) → (g : Fin N) → GlobalBirthRawStep (R := R g) (a i g) (a (i + 1) g))
  (cap : Nat → Nat)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def globalBirthJointHistoryKernel (i : Nat)
    (z w : GlobalBirthJointPhase R) : ℂ :=
  globalBirthJointCutKernel (steps i) (cap i) (cap (i + 1)) z w
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_joint_history_phase_row_eq :
    (fun i => globalBirthJointCutPhaseRow (steps i) (cap i) (cap (i + 1))) =
      finiteKernelPullback (globalBirthJointHistoryKernel a steps cap) := by
  funext i F w
  exact global_birth_joint_cut_phase_row_eq (steps i) (cap i) (cap (i + 1)) F w
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_joint_phase_history_trace_pairing
    (initial F : GlobalBirthJointPhase R → ℂ) (n : Nat) :
    (∑ w, initial w * globalBirthJointPhaseHistory a steps cap n F w) =
      ∑ x : Fin (n + 1) → GlobalBirthJointPhase R,
        F (x (Fin.last n)) *
          finiteChronologicalPrefix (globalBirthJointHistoryKernel a steps cap) initial n x := by
  unfold globalBirthJointPhaseHistory
  rw [global_birth_joint_history_phase_row_eq]
  exact finite_row_composition_trace_pairing _ initial F n
end
section
open Finset
open scoped Classical
section Initial
variable {N : ℕ} {P : Fin N → Type*} [∀ g, Fintype (P g)]
  [∀ g, DecidableEq (P g)] {R : (g : Fin N) → P g → Type*}
  [∀ g p, Fintype (R g p)] [∀ g p, DecidableEq (R g p)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [∀ g p, Fintype (R g p)] in
theorem ghost_phase_joint_initial_tensor_point_mass
    (a : (g : Fin N) → P g → Bool) (β : (g : Fin N) → P g → ℝ)
    (z : GlobalBirthJointPhase R) :
    (∏ g, ∏ p, ghostPhaseInitial (a g p) (β g p) (z g p)) =
      if z = (fun g => ghostPhaseInitialState (a g)) then
        ∏ g, ∏ p, if a g p then β g p else 1
      else 0 := by
  simp_rw [ghost_phase_initial_tensor_point_mass]
  by_cases hz : z = (fun g => ghostPhaseInitialState (a g))
  · subst z
    simp only [ite_true]
  · rw [if_neg hz]
    have hg : ∃ g, z g ≠ ghostPhaseInitialState (a g) := by
      by_contra h
      apply hz
      funext g
      exact not_not.mp (not_exists.mp h g)
    obtain ⟨g, hg⟩ := hg
    exact prod_eq_zero (mem_univ g) (if_neg hg)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_joint_initial_tensor_sum
    (a : (g : Fin N) → P g → Bool) (β : (g : Fin N) → P g → ℝ)
    (F : GlobalBirthJointPhase R → ℂ) :
    (∑ z, ((∏ g, ∏ p, ghostPhaseInitial (a g p) (β g p) (z g p) : ℝ) : ℂ) * F z) =
      ((∏ g, ∏ p, if a g p then β g p else 1 : ℝ) : ℂ) *
        F (fun g => ghostPhaseInitialState (a g)) := by
  simp_rw [ghost_phase_joint_initial_tensor_point_mass]
  simp only [apply_ite, Complex.ofReal_zero, ite_mul, zero_mul, sum_ite_eq', mem_univ, if_true]
variable [∀ g p, AddGroup (R g p)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_joint_initial_terminal_pairing
    (a : ℕ → (g : Fin N) → P g → Bool)
    (steps : (i : ℕ) → (g : Fin N) → GlobalBirthRawStep (R := R g) (a i g) (a (i + 1) g))
    (cap : ℕ → ℕ) (β : (g : Fin N) → P g → ℝ) (n : ℕ) :
    (∑ w, ((∏ g, ∏ p, ghostPhaseInitial (a 0 g p) (β g p) (w g p) : ℝ) : ℂ) *
      globalBirthJointPhaseHistory a steps cap n
        (fun z => ((∏ g, ∏ p, ghostPhaseTerminal (a n g p) (z g p) : ℝ) : ℂ)) w) =
      ((∏ g, ∏ p, if a 0 g p then β g p else 1 : ℝ) : ℂ) *
        globalBirthJointRawHistory a steps cap n
          (fun s => if ∀ g, (s g).2.1 = 0 then 1 else 0) (globalBirthJointInitial (a 0)) := by
  rw [ghost_phase_joint_initial_tensor_sum, global_birth_joint_raw_history_empty_boundary]
  rfl
end Initial
end
section
open Finset
open scoped Classical
section Events
variable {P : Type*} [Fintype P] [DecidableEq P] {R : P → Type*}
  [∀ p, AddGroup (R p)] [∀ p, DecidableEq (R p)] {a b : P → Bool}
end Events
section Paths
variable {P : Type*} [Fintype P] [DecidableEq P] {R : P → Type*}
  [∀ p, AddGroup (R p)] [∀ p, DecidableEq (R p)]
  (a : ℕ → P → Bool) (steps : ∀ i, GlobalBirthRawStep (R := R) (a i) (a (i + 1)))
end Paths
end
section
open Finset Classical
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_tuple_log_cell_correlation_bound (hZ : PrimitiveZeroFreeHalfPlane) :
    ∃ C : ℝ, 0 < C ∧ ∀ (q r : ℕ), 0 < q → 0 < r →
      ∀ (χ : DirichletCharacter ℂ q) (ψ : DirichletCharacter ℂ r),
      χ.IsPrimitive → ψ.IsPrimitive →
      (⟨q, χ⟩ : (n : ℕ) × DirichletCharacter ℂ n) ≠ ⟨r, ψ⟩ →
      ∀ {I : Type*} [Fintype I] [DecidableEq I],
      ∀ (P : I → Finset ℕ) (V : I → ℝ) (i : I),
      (∀ j, 0 < V j) → (∀ j p, p ∈ P j → 0 < p) →
      (∀ j, ∑ p ∈ P j, 1 / (p : ℝ) = V j) →
      ∀ a b : ℝ, P i = primeBand a b → 2 ≤ a → 0 ≤ b →
      ∀ h : ℝ, 0 < h → ∀ d : ℤ,
        ‖∑ x : (∀ j, P j),
          if upperLogCell h (Real.log (∏ j, (x j).val : ℕ)) = d then
            (finiteProductWeight (physicalLabelLaw V) x : ℂ) *
              χ ((∏ j, (x j).val : ℕ) : ZMod q) *
              star (ψ ((∏ j, (x j).val : ℕ) : ZMod r)) else 0‖ ≤
            (C / V i) * a ^ (-(1 : ℝ) / 32) * (1 + Real.log (q * r : ℕ) / Real.log a) := by
  obtain ⟨C, hC, hbound⟩ := prime_tuple_cell_correlation_bound hZ
  refine ⟨C, hC, ?_⟩
  intro q r hq hr χ ψ hχ hψ hne I _ _ P V i hV hp hmass a b hPi ha hb h hh d
  let U := Real.exp (((d : ℝ) - 1) * h)
  let W := Real.exp ((d : ℝ) * h)
  have hbnd := hbound q r hq hr χ ψ hχ hψ hne P V i hV hp hmass a b hPi ha hb U W
    (Real.exp_pos _).le (Real.exp_pos _).le
  have heq (x : ∀ j, P j) :
      (if upperLogCell h (Real.log (∏ j, (x j).val : ℕ)) = d then
        (finiteProductWeight (physicalLabelLaw V) x : ℂ) *
          χ ((∏ j, (x j).val : ℕ) : ZMod q) *
          star (ψ ((∏ j, (x j).val : ℕ) : ZMod r)) else 0) =
      (finiteProductWeight (physicalLabelLaw V) x : ℂ) *
        (if U < ((∏ j, (x j).val : ℕ) : ℝ) ∧ ((∏ j, (x j).val : ℕ) : ℝ) ≤ W
        then χ ((∏ j, (x j).val : ℕ) : ZMod q) *
          star (ψ ((∏ j, (x j).val : ℕ) : ZMod r)) else 0) := by
    have hn : 0 < ∏ j, (x j).val := Finset.prod_pos (fun j _ => hp j _ (x j).property)
    simp only [upper_log_cell_nat_eq_iff hh hn]
    change (if U < _ ∧ _ ≤ W then _ else _) = _
    split_ifs <;> simp only [mul_assoc, mul_zero]
  rw [Finset.sum_congr rfl (fun x _ => heq x)]
  exact hbnd
end
section
open Finset
open scoped Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_joint_weighted_empty_history_product
    {N : ℕ} {P : Fin N → Type*} [∀ g, Fintype (P g)] [∀ g, DecidableEq (P g)]
    {R : (g : Fin N) → P g → Type*} [∀ g p, AddGroup (R g p)]
    [∀ g p, Fintype (R g p)] [∀ g p, DecidableEq (R g p)]
    (a : ℕ → (g : Fin N) → P g → Bool)
    (steps : (i : ℕ) → (g : Fin N) → GlobalBirthRawStep (R := R g) (a i g) (a (i + 1) g))
    (cap : ℕ → ℕ) (β : (g : Fin N) → P g → ℝ) (n : ℕ) :
    ((∏ g, ∏ p, if a 0 g p then β g p else 1 : ℝ) : ℂ) *
      globalBirthJointRawHistory a steps cap n
        (fun s => if ∀ g, (s g).2.1 = 0 then 1 else 0) (globalBirthJointInitial (a 0)) =
    ∑ x : Fin (n + 1) → GlobalBirthJointPhase R,
      ((∏ g, ∏ p, ghostPhaseTerminal (a n g p) (x (Fin.last n) g p) : ℝ) : ℂ) *
        (((∏ g, ∏ p, ghostPhaseInitial (a 0 g p) (β g p) (x 0 g p) : ℝ) : ℂ) *
          ∏ j : Fin n, globalBirthJointHistoryKernel a steps cap j.val (x j.succ) (x j.castSucc)) := by
  rw [← global_birth_joint_initial_terminal_pairing a steps cap β n]
  exact global_birth_joint_phase_history_trace_pairing a steps cap _ _ n
end
section
open Finset
section Initial
variable {N : Nat} {P : Fin N → Type*} [∀ g, Fintype (P g)]
  [∀ g, DecidableEq (P g)] {R : (g : Fin N) → P g → Type*}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [∀ g, DecidableEq (P g)] in
theorem global_birth_joint_initial_pending_zero (a : (g : Fin N) → P g → Bool) :
    globalBirthJointPending (R := R) (fun g => ghostPhaseInitialState (a g)) = 0 := by
  classical
  apply sum_eq_zero
  intro g _
  have he : ghostPhasePendingSupport (R := R g) (ghostPhaseInitialState (a g)) = ∅ := by
    ext p
    change (p ∈ univ.filter (fun q => ∃ r,
      ghostPhaseInitialState (R := R g) (a g) q = some (some (some r)))) ↔ p ∈ (∅ : Finset (P g))
    simp only [mem_filter, mem_univ, true_and, Finset.notMem_empty]
    unfold ghostPhaseInitialState
    split_ifs <;> simp
  rw [he, card_empty]
variable [∀ g p, DecidableEq (R g p)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_joint_initial_zero_of_pending
    (a : (g : Fin N) → P g → Bool) (β : (g : Fin N) → P g → ℝ)
    (cap : Nat) (z : GlobalBirthJointPhase R) (hz : ¬ globalBirthJointPending z ≤ cap) :
    ((∏ g, ∏ p, ghostPhaseInitial (a g p) (β g p) (z g p) : ℝ) : ℂ) = 0 := by
  classical
  rw [ghost_phase_joint_initial_tensor_point_mass]
  have hne : z ≠ (fun g => ghostPhaseInitialState (a g)) := by
    intro he
    apply hz
    rw [he, global_birth_joint_initial_pending_zero]
    exact Nat.zero_le cap
  rw [if_neg hne, Complex.ofReal_zero]
end Initial
section History
variable {N : Nat} {P : Fin N → Type*} [∀ g, Fintype (P g)]
  [∀ g, DecidableEq (P g)] {R : (g : Fin N) → P g → Type*}
  [∀ g p, AddGroup (R g p)] [∀ g p, Fintype (R g p)]
  [∀ g p, DecidableEq (R g p)]
  (a : Nat → (g : Fin N) → P g → Bool)
  (steps : (i : Nat) → (g : Fin N) → GlobalBirthRawStep (R := R g) (a i g) (a (i + 1) g))
  (cap : Nat → Nat)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_joint_prefix_output_only
    (initial : GlobalBirthJointPhase R → ℂ)
    (hinit : ∀ z, ¬ globalBirthJointPending z ≤ cap 0 → initial z = 0)
    (n : Nat) (x : Fin (n + 1) → GlobalBirthJointPhase R) :
    finiteChronologicalPrefix (globalBirthJointHistoryKernel a steps cap) initial n x =
      finiteChronologicalPrefix (fun i => globalBirthJointKernel (steps i) (cap (i + 1)))
        initial n x := by
  have he : globalBirthJointHistoryKernel a steps cap =
      finiteInputMaskedKernel (fun i z => globalBirthJointPending z ≤ cap i)
        (fun i => globalBirthJointKernel (steps i) (cap (i + 1))) := by
    funext i z w
    unfold globalBirthJointHistoryKernel globalBirthJointCutKernel finiteInputMaskedKernel
    split_ifs <;> rfl
  rw [he]
  apply finite_chronological_input_masks_collapse
    (fun i z => globalBirthJointPending z ≤ cap i)
    (fun i => globalBirthJointKernel (steps i) (cap (i + 1))) initial
  · intro i z w hz
    exact if_neg hz
  · exact hinit
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_joint_initial_prefix_output_only
    (β : (g : Fin N) → P g → ℝ) (n : Nat)
    (x : Fin (n + 1) → GlobalBirthJointPhase R) :
    finiteChronologicalPrefix (globalBirthJointHistoryKernel a steps cap)
      (fun z => ((∏ g, ∏ p, ghostPhaseInitial (a 0 g p) (β g p) (z g p) : ℝ) : ℂ)) n x =
    finiteChronologicalPrefix (fun i => globalBirthJointKernel (steps i) (cap (i + 1)))
      (fun z => ((∏ g, ∏ p, ghostPhaseInitial (a 0 g p) (β g p) (z g p) : ℝ) : ℂ)) n x :=
  global_birth_joint_prefix_output_only a steps cap _
    (ghost_phase_joint_initial_zero_of_pending (a 0) β (cap 0)) n x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem global_birth_joint_initial_trace_output_only
    (β : (g : Fin N) → P g → ℝ) (F : GlobalBirthJointPhase R → ℂ) (n : Nat) :
    (∑ x : Fin (n + 1) → GlobalBirthJointPhase R,
      F (x (Fin.last n)) * finiteChronologicalPrefix (globalBirthJointHistoryKernel a steps cap)
        (fun z => ((∏ g, ∏ p, ghostPhaseInitial (a 0 g p) (β g p) (z g p) : ℝ) : ℂ)) n x) =
    ∑ x : Fin (n + 1) → GlobalBirthJointPhase R,
      F (x (Fin.last n)) *
        finiteChronologicalPrefix (fun i => globalBirthJointKernel (steps i) (cap (i + 1)))
          (fun z => ((∏ g, ∏ p, ghostPhaseInitial (a 0 g p) (β g p) (z g p) : ℝ) : ℂ)) n x := by
  apply sum_congr rfl
  intro x _
  rw [global_birth_joint_initial_prefix_output_only a steps cap β n x]
end History
end
section
open Finset Classical
section
variable {J K G : Type*} {P : G → Type*}
  (n : ∀ g, P g → ℕ) (Δ D : K → G → ℤ) (t : G → ℕ) (B : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def MixedMemoryEvent : (J ⊕ K) →
    ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t B → Type _
  | .inl _, s => CoupledGhostEvent t B s
  | .inr k, s => UnrestrictedJointEvent n (Δ k) (D k) t B s
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable abbrev mixedMemoryEventFintype [Fintype G] [∀ g, Fintype (P g)]
    [∀ g p, NeZero (n g p)] (k : J ⊕ K)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t B) :
    Fintype (MixedMemoryEvent n Δ D t B k s) := by
  cases k <;> dsimp [MixedMemoryEvent] <;> infer_instance
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def mixedMemoryEventTarget (k : J ⊕ K)
    (s : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t B) :
    MixedMemoryEvent n Δ D t B k s →
      ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) t B :=
  match k with
  | .inl _ => coupledGhostJointEventTarget t B s
  | .inr k => unrestrictedJointEventTarget n (Δ k) (D k) t B s
end
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_tuple_character_norm_one {I : Type*} [Fintype I]
    (P : I → Finset ℕ) {q : ℕ} (χ : DirichletCharacter ℂ q)
    (hcop : ∀ i p, p ∈ P i → p.Coprime q) (x : ∀ i, P i) :
    ‖χ ((∏ i, (x i).val : ℕ) : ZMod q)‖ = 1 := by
  have hc : (∏ i, (x i).val : ℕ).Coprime q :=
    Nat.coprime_prod_left_iff.mpr (fun i _ => hcop i _ (x i).property)
  obtain ⟨u, hu⟩ := (ZMod.isUnit_iff_coprime _ _).mpr hc
  rw [← hu]
  exact χ.unit_norm_eq_one u
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_tuple_log_cell_kernel_energy (hZ : PrimitiveZeroFreeHalfPlane) :
    ∃ C : ℝ, 0 < C ∧
      ∀ {T : Type*} [Fintype T] (q : T → ℕ) (χ : (t : T) → DirichletCharacter ℂ (q t)),
      (∀ t, 0 < q t) → (∀ t, (χ t).IsPrimitive) →
      Function.Injective (fun t => (⟨q t, χ t⟩ : (n : ℕ) × DirichletCharacter ℂ n)) →
      ∀ Q : ℕ, 0 < Q → (∀ t, q t ≤ Q) →
      ∀ {I : Type*} [Fintype I] [DecidableEq I],
      ∀ (P : I → Finset ℕ) (V : I → ℝ) (i : I),
      (∀ j, 0 < V j) → (∀ j p, p ∈ P j → 0 < p) →
      (∀ j, ∑ p ∈ P j, 1 / (p : ℝ) = V j) →
      (∀ t j p, p ∈ P j → p.Coprime (q t)) →
      ∀ a b : ℝ, P i = primeBand a b → 2 ≤ a → 0 ≤ b →
      ∀ h ξ : ℝ, 0 < h → 0 < ξ → ∀ kept : Finset ℤ,
      (∀ d ∈ kept, ξ ≤ finiteCellMass (finiteProductWeight (physicalLabelLaw (P := P) V))
        (fun x => upperLogCell h (Real.log (∏ j, (x j).val : ℕ))) d) →
      (Fintype.card T - 1 : ℕ) *
        (((C / V i) * a ^ (-(1 : ℝ) / 32) *
          (1 + Real.log (Q * Q : ℕ) / Real.log a)) / ξ) ≤ 1 →
      ∀ f : (∀ j, P j) → ℂ,
        (∑ x, finiteProductWeight (physicalLabelLaw (P := P) V) x *
          ‖∑ y, (finiteProductWeight (physicalLabelLaw (P := P) V) y : ℂ) *
            finiteCellFrameKernel (finiteProductWeight (physicalLabelLaw (P := P) V))
              (fun z => upperLogCell h (Real.log (∏ j, (z j).val : ℕ))) kept
              (fun t z => star (χ t ((∏ j, (z j).val : ℕ) : ZMod (q t)))) x y * f y‖ ^ 2) ≤
        4 * ∑ x, finiteProductWeight (physicalLabelLaw (P := P) V) x * ‖f x‖ ^ 2 := by
  obtain ⟨C, hC, hbnd⟩ := prime_tuple_log_cell_correlation_bound hZ
  refine ⟨C, hC, ?_⟩
  intro T _ q χ hq hχ hinj Q hQ hqQ I _ _ P V i hV hp hmass hcop a b hPi ha hb h ξ hh hξ kept hkept hsmall f
  have hVi := hV i
  have ha0 : 0 < a := by linarith
  have hlog : 0 < Real.log a := Real.log_pos (by linarith)
  have hQ1 : (1 : ℝ) ≤ (Q * Q : ℕ) := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.mul_ne_zero (Nat.ne_of_gt hQ) (Nat.ne_of_gt hQ))
  have hδ : 0 ≤ (C / V i) * a ^ (-(1 : ℝ) / 32) *
      (1 + Real.log (Q * Q : ℕ) / Real.log a) := by
    have := Real.log_nonneg hQ1
    positivity
  refine finite_cell_kernel_energy_of_raw_gram
    (finiteProductWeight (physicalLabelLaw (P := P) V)) ?_
    (fun z => upperLogCell h (Real.log (∏ j, (z j).val : ℕ))) kept hδ hξ hkept
    (fun t z => star (χ t ((∏ j, (z j).val : ℕ) : ZMod (q t)))) ?_ hsmall ?_ f
  · intro x
    exact Finset.prod_nonneg (fun j _ => physical_label_law_nonneg V (fun k => (hV k).le) j (x j))
  · intro t x _
    rw [norm_star]
    exact prime_tuple_character_norm_one P (χ t) (hcop t) x
  · intro d hd t s hts
    have hraw := hbnd (q t) (q s) (hq t) (hq s) (χ t) (χ s) (hχ t) (hχ s)
      (fun he => hts (hinj he)) P V i hV hp hmass a b hPi ha hb h hh d
    have hqprod : (0 : ℝ) < (q t * q s : ℕ) := by exact_mod_cast Nat.mul_pos (hq t) (hq s)
    have hprod : (q t * q s : ℕ) ≤ Q * Q := Nat.mul_le_mul (hqQ t) (hqQ s)
    have hlogs : Real.log (q t * q s : ℕ) ≤ Real.log (Q * Q : ℕ) :=
      Real.log_le_log hqprod (by exact_mod_cast hprod)
    have hmono : (C / V i) * a ^ (-(1 : ℝ) / 32) *
        (1 + Real.log (q t * q s : ℕ) / Real.log a) ≤
        (C / V i) * a ^ (-(1 : ℝ) / 32) *
        (1 + Real.log (Q * Q : ℕ) / Real.log a) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl (div_le_div_of_nonneg_right hlogs hlog.le)) (by positivity)
    simpa only [starRingEnd_apply, star_star] using hraw.trans hmono
end
section
open Finset
open scoped Classical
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
end ResiduePath
end
section
open Finset Classical
section
variable {J K G : Type*} [Fintype G] [DecidableEq G]
  {P : G → Type*} [∀ g, Fintype (P g)]
  (n : ∀ g, P g → ℕ) [∀ g p, NeZero (n g p)]
  (Δ D : K → G → ℤ) (μ : ∀ g, P g → ℝ) (q : J → ℝ)
  (ρ : ℝ) (V : G → ℝ) (t : G → ℕ) (B : ℕ)
end
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
abbrev BoundedPrimitiveCharacter (Q : ℕ) :=
  {t : (n : Fin Q) × DirichletCharacter ℂ (n.val + 1) // t.2.IsPrimitive}
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def boundedPrimitiveModulus {Q : ℕ} (t : BoundedPrimitiveCharacter Q) : ℕ :=
  t.val.1.val + 1
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def boundedPrimitiveValue {Q : ℕ} (t : BoundedPrimitiveCharacter Q) :
    DirichletCharacter ℂ (boundedPrimitiveModulus t) := t.val.2
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded_primitive_modulus_pos {Q : ℕ} (t : BoundedPrimitiveCharacter Q) :
    0 < boundedPrimitiveModulus t := Nat.zero_lt_succ _
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded_primitive_modulus_le {Q : ℕ} (t : BoundedPrimitiveCharacter Q) :
    boundedPrimitiveModulus t ≤ Q := t.val.1.isLt
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded_primitive_value_primitive {Q : ℕ} (t : BoundedPrimitiveCharacter Q) :
    (boundedPrimitiveValue t).IsPrimitive := t.property
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded_primitive_character_card_le (Q : ℕ) :
    Fintype.card (BoundedPrimitiveCharacter Q) ≤ Q * Q := by
  calc
    _ ≤ Fintype.card ((n : Fin Q) × DirichletCharacter ℂ (n.val + 1)) :=
      Fintype.card_subtype_le _
    _ = ∑ n : Fin Q, Fintype.card (DirichletCharacter ℂ (n.val + 1)) := Fintype.card_sigma
    _ ≤ ∑ _n : Fin Q, Q := by
      apply Finset.sum_le_sum
      intro n _
      rw [← Nat.card_eq_fintype_card, DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity]
      exact (Nat.totient_le _).trans n.isLt
    _ = Q * Q := by simp
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded_primitive_character_injective (Q : ℕ) :
    Function.Injective (fun t : BoundedPrimitiveCharacter Q =>
      (⟨boundedPrimitiveModulus t, boundedPrimitiveValue t⟩ : (n : ℕ) × DirichletCharacter ℂ n)) := by
  rintro ⟨⟨i, χ⟩, hi⟩ ⟨⟨j, ψ⟩, hj⟩ he
  have hn : i.val + 1 = j.val + 1 := congrArg Sigma.fst he
  have hij : i = j := Fin.ext (Nat.add_right_cancel hn)
  subst j
  have hc : χ = ψ := eq_of_heq (Sigma.mk.inj he).2
  subst ψ
  rfl
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_sieve_local_bounds {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1) {h : ℕ} (hh : Even h) :
    0 ≤ exclusionTruncation s w (h + 1) ∧
    (∏ i ∈ s, (1 - w i)) ≤ exclusionTruncation s w (h + 1) ∧
    exclusionTruncation s w (h + 1) - (∏ i ∈ s, (1 - w i)) ≤
      exclusionElementary s w (h + 1) := by
  have hb := exclusion_bonferroni s w hw (h + 1)
  rw [pow_succ, hh.neg_one_pow, one_mul] at hb
  have hprod : 0 ≤ ∏ i ∈ s, (1 - w i) :=
    prod_nonneg (fun i hi => sub_nonneg.mpr (hw i hi).2)
  constructor
  · linarith [hb.1]
  constructor <;> linarith [hb.1, hb.2]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_sieve_log_factor_lower {η u : ℝ} (hη : 0 < η)
    (hu0 : 0 ≤ u) (hu1 : u ≤ 1 - η) : -u / η ≤ Real.log (1 - u) := by
  have hden : 0 < 1 - u := by linarith
  have hηden : η ≤ 1 - u := by linarith
  have hdiv : u / (1 - u) ≤ u / η := div_le_div_of_nonneg_left hu0 hη hηden
  have hlog := Real.one_sub_inv_le_log_of_pos hden
  have he : 1 - (1 - u)⁻¹ = -u / (1 - u) := by field_simp; ring
  rw [he] at hlog
  have hneg : -u / η ≤ -u / (1 - u) := by
    simpa only [neg_div] using neg_le_neg hdiv
  exact hneg.trans hlog
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_sieve_avoidance_lower {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    {η C : ℝ} (hη : 0 < η) (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1 - η)
    (hsum : (∑ i ∈ s, w i) ≤ C) :
    Real.exp (-C / η) ≤ ∏ i ∈ s, (1 - w i) := by
  have hf : ∀ i ∈ s, Real.exp (-w i / η) ≤ 1 - w i := by
    intro i hi
    have hpos : 0 < 1 - w i := by linarith [(hw i hi).2]
    exact (Real.exp_le_exp.mpr (block_sieve_log_factor_lower hη (hw i hi).1 (hw i hi).2)).trans_eq
      (Real.exp_log hpos)
  calc
    _ ≤ Real.exp (-(∑ i ∈ s, w i) / η) :=
      Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg hsum) hη.le)
    _ = ∏ i ∈ s, Real.exp (-w i / η) := by
      rw [← Real.exp_sum]
      congr 1
      rw [← sum_neg_distrib, sum_div]
    _ ≤ _ := prod_le_prod₀ (fun _ _ => (Real.exp_pos _).le) hf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_sieve_relative_error_bound {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    {η C : ℝ} (hη : 0 < η) (hC : 0 ≤ C)
    (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1 - η)
    (hsum : (∑ i ∈ s, w i) ≤ C) (h : ℕ) :
    exclusionElementary s w (h + 1) / (∏ i ∈ s, (1 - w i)) ≤
      Real.exp (C / η) * (C^(h + 1) / ((h + 1).factorial : ℝ)) := by
  have ha := block_sieve_avoidance_lower s w hη hw hsum
  have ha0 : 0 < ∏ i ∈ s, (1 - w i) := (Real.exp_pos _).trans_le ha
  have hE : exclusionElementary s w (h + 1) ≤ C^(h + 1) / ((h + 1).factorial : ℝ) := by
    apply (exclusion_elementary_le_pow_div_factorial s w (fun i hi => (hw i hi).1) (h + 1)).trans
    exact div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (sum_nonneg (fun i hi => (hw i hi).1)) hsum _)
      (Nat.cast_nonneg _)
  calc
    _ ≤ (C^(h + 1) / ((h + 1).factorial : ℝ)) / (∏ i ∈ s, (1 - w i)) :=
      div_le_div_of_nonneg_right hE ha0.le
    _ ≤ (C^(h + 1) / ((h + 1).factorial : ℝ)) / Real.exp (-C / η) :=
      div_le_div_of_nonneg_left (by positivity) (Real.exp_pos _) ha
    _ = _ := by rw [neg_div, Real.exp_neg, div_inv_eq_mul]; ring
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_product_correction_insert {G : Type*} [DecidableEq G]
    (s : Finset G) (U E : G → ℝ) {a : G} (ha : a ∉ s) :
    (∑ g ∈ insert a s, E g * ∏ k ∈ (insert a s).erase g, U k) =
      E a * (∏ k ∈ s, U k) +
        U a * (∑ g ∈ s, E g * ∏ k ∈ s.erase g, U k) := by
  rw [sum_insert ha, erase_insert ha, mul_sum]
  congr 1
  apply sum_congr rfl
  intro g hg
  have hag : a ≠ g := by
    intro h
    exact ha (h ▸ hg)
  rw [erase_insert_of_ne hag, prod_insert (not_mem_subset (erase_subset _ _) ha)]
  ring
section
variable
  {G : Type*}
  [sharedInstance1 : DecidableEq G]
  (s : Finset G)
  (I U E : G → ℝ)
  (hI : ∀ g ∈ s, 0 ≤ I g)
  (hIU : ∀ g ∈ s, I g ≤ U g)
  (hE : ∀ g ∈ s, U g - I g ≤ E g)
include G sharedInstance1 s I U E hI hIU hE
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_product_difference_bound  :
    0 ≤ (∏ g ∈ s, U g) - (∏ g ∈ s, I g) ∧
      (∏ g ∈ s, U g) - (∏ g ∈ s, I g) ≤
        ∑ g ∈ s, E g * ∏ k ∈ s.erase g, U k := by
  refine ⟨sub_nonneg.mpr (prod_le_prod₀ hI hIU), ?_⟩
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have hIa : 0 ≤ I a := hI a (mem_insert_self _ _)
    have hIUa : I a ≤ U a := hIU a (mem_insert_self _ _)
    have hEa : U a - I a ≤ E a := hE a (mem_insert_self _ _)
    have hIs : ∀ g ∈ s, 0 ≤ I g := fun g hg => hI g (mem_insert_of_mem hg)
    have hIUs : ∀ g ∈ s, I g ≤ U g := fun g hg => hIU g (mem_insert_of_mem hg)
    have hEs : ∀ g ∈ s, U g - I g ≤ E g :=
      fun g hg => hE g (mem_insert_of_mem hg)
    have hUs : 0 ≤ ∏ g ∈ s, U g :=
      prod_nonneg (fun g hg => (hIs g hg).trans (hIUs g hg))
    have hCs : 0 ≤ ∑ g ∈ s, E g * ∏ k ∈ s.erase g, U k := by
      apply sum_nonneg
      intro g hg
      apply mul_nonneg
      · exact (sub_nonneg.mpr (hIUs g hg)).trans (hEs g hg)
      · exact prod_nonneg (fun k hk =>
          (hIs k (mem_of_mem_erase hk)).trans (hIUs k (mem_of_mem_erase hk)))
    have h1 := mul_le_mul_of_nonneg_right hEa hUs
    have h2 := mul_le_mul_of_nonneg_left (ih hIs hIUs hEs) hIa
    have h3 := mul_le_mul_of_nonneg_right hIUa hCs
    rw [prod_insert ha, prod_insert ha, block_product_correction_insert s U E ha]
    nlinarith
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_product_sandwich  :
    (∏ g ∈ s, U g) - (∑ g ∈ s, E g * ∏ k ∈ s.erase g, U k) ≤
        (∏ g ∈ s, I g) ∧
      (∏ g ∈ s, I g) ≤ (∏ g ∈ s, U g) := by
  have h := block_product_difference_bound s I U E hI hIU hE
  constructor <;> linarith [h.1, h.2]
end
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def blockSieveUpperSupport {G : Type*} (J : Finset G) (h n : G → ℕ) : Prop :=
  ∀ g ∈ J, n g ≤ h g
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def blockSieveCorrectionSupport {G : Type*} (J : Finset G) (h n : G → ℕ) (j : G) : Prop :=
  j ∈ J ∧ n j = h j + 1 ∧ ∀ g ∈ J, g ≠ j → n g ≤ h g
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_sieve_upper_correction_disjoint {G : Type*} {J : Finset G}
    {h n : G → ℕ} {j : G} (hu : blockSieveUpperSupport J h n)
    (hj : blockSieveCorrectionSupport J h n j) : False := by
  have := hu j hj.1
  have := hj.2.1
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_sieve_correction_support_unique {G : Type*} {J : Finset G}
    {h n : G → ℕ} {j k : G} (hj : blockSieveCorrectionSupport J h n j)
    (hk : blockSieveCorrectionSupport J h n k) : j = k := by
  by_contra hne
  have := hk.2.2 j hj.1 hne
  have := hj.2.1
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def blockSieveUpperCoefficient {G : Type*} (J : Finset G) (h n : G → ℕ) : ℝ := by
  classical
  exact if blockSieveUpperSupport J h n then (-1 : ℝ)^(∑ g ∈ J, n g) else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def blockSieveCorrectionAt {G : Type*} (J : Finset G) (h n : G → ℕ) (j : G) : ℝ := by
  classical
  exact if blockSieveCorrectionSupport J h n j then (-1 : ℝ)^(∑ g ∈ J.erase j, n g) else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def blockSieveCorrectionCoefficient {G : Type*} (J : Finset G) (h n : G → ℕ) : ℝ :=
  ∑ j ∈ J, blockSieveCorrectionAt J h n j
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def blockSieveLowerCoefficient {G : Type*} (J : Finset G) (h n : G → ℕ) : ℝ :=
  blockSieveUpperCoefficient J h n - blockSieveCorrectionCoefficient J h n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_sieve_upper_coefficient_ne_zero_iff {G : Type*} (J : Finset G) (h n : G → ℕ) :
    blockSieveUpperCoefficient J h n ≠ 0 ↔ blockSieveUpperSupport J h n := by
  classical
  by_cases hs : blockSieveUpperSupport J h n <;> simp [blockSieveUpperCoefficient, hs]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_sieve_correction_at_ne_zero_iff {G : Type*} (J : Finset G) (h n : G → ℕ) (j : G) :
    blockSieveCorrectionAt J h n j ≠ 0 ↔ blockSieveCorrectionSupport J h n j := by
  classical
  by_cases hs : blockSieveCorrectionSupport J h n j <;> simp [blockSieveCorrectionAt, hs]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_sieve_correction_coefficient_eq_at {G : Type*} {J : Finset G}
    {h n : G → ℕ} {j : G} (hj : blockSieveCorrectionSupport J h n j) :
    blockSieveCorrectionCoefficient J h n = blockSieveCorrectionAt J h n j := by
  classical
  apply sum_eq_single j
  · intro k _ hkj
    apply not_ne_iff.mp
    intro hk
    exact hkj (block_sieve_correction_support_unique
      ((block_sieve_correction_at_ne_zero_iff J h n k).mp hk) hj)
  · exact fun hnot => (hnot hj.1).elim
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_sieve_correction_coefficient_eq_zero {G : Type*} {J : Finset G}
    {h n : G → ℕ} (hn : ¬ ∃ j, blockSieveCorrectionSupport J h n j) :
    blockSieveCorrectionCoefficient J h n = 0 := by
  classical
  apply sum_eq_zero
  intro j _
  exact not_ne_iff.mp (fun hj => hn ⟨j, (block_sieve_correction_at_ne_zero_iff J h n j).mp hj⟩)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_sieve_correction_coefficient_ne_zero_iff {G : Type*} (J : Finset G) (h n : G → ℕ) :
    blockSieveCorrectionCoefficient J h n ≠ 0 ↔ ∃! j, blockSieveCorrectionSupport J h n j := by
  classical
  constructor
  · intro hc
    have hex : ∃ j, blockSieveCorrectionSupport J h n j := by
      by_contra hn
      exact hc (block_sieve_correction_coefficient_eq_zero hn)
    obtain ⟨j, hj⟩ := hex
    exact ⟨j, hj, fun k hk => block_sieve_correction_support_unique hk hj⟩
  · rintro ⟨j, hj, _⟩
    rw [block_sieve_correction_coefficient_eq_at hj]
    exact (block_sieve_correction_at_ne_zero_iff J h n j).mpr hj
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_sieve_correction_coefficient_eq_zero_of_upper {G : Type*} {J : Finset G}
    {h n : G → ℕ} (hu : blockSieveUpperSupport J h n) :
    blockSieveCorrectionCoefficient J h n = 0 := by
  apply block_sieve_correction_coefficient_eq_zero
  rintro ⟨j, hj⟩
  exact block_sieve_upper_correction_disjoint hu hj
section
variable
  {G : Type*}
  (J : Finset G)
  (h n : G → ℕ)
include G J h n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem abs_block_sieve_upper_coefficient_le_one  :
    |blockSieveUpperCoefficient J h n| ≤ 1 := by
  classical
  unfold blockSieveUpperCoefficient
  split_ifs <;> simp [abs_pow]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem abs_block_sieve_correction_at_le_one  (j : G) :
    |blockSieveCorrectionAt J h n j| ≤ 1 := by
  classical
  unfold blockSieveCorrectionAt
  split_ifs <;> simp [abs_pow]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem abs_block_sieve_correction_coefficient_le_one  :
    |blockSieveCorrectionCoefficient J h n| ≤ 1 := by
  classical
  by_cases hex : ∃ j, blockSieveCorrectionSupport J h n j
  · obtain ⟨j, hj⟩ := hex
    rw [block_sieve_correction_coefficient_eq_at hj]
    exact abs_block_sieve_correction_at_le_one J h n j
  · rw [block_sieve_correction_coefficient_eq_zero hex]
    norm_num
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_sieve_lower_coefficient_ne_zero_iff  :
    blockSieveLowerCoefficient J h n ≠ 0 ↔
      blockSieveUpperSupport J h n ∨ ∃! j, blockSieveCorrectionSupport J h n j := by
  classical
  by_cases hu : blockSieveUpperSupport J h n
  · have hc := block_sieve_correction_coefficient_eq_zero_of_upper hu
    simp [blockSieveLowerCoefficient, hc, (block_sieve_upper_coefficient_ne_zero_iff J h n).mpr hu, hu]
  · have hz : blockSieveUpperCoefficient J h n = 0 :=
      not_ne_iff.mp (fun hn => hu ((block_sieve_upper_coefficient_ne_zero_iff J h n).mp hn))
    simp only [blockSieveLowerCoefficient, hz, zero_sub, neg_ne_zero, hu, false_or]
    exact block_sieve_correction_coefficient_ne_zero_iff J h n
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem abs_block_sieve_lower_coefficient_le_one  :
    |blockSieveLowerCoefficient J h n| ≤ 1 := by
  classical
  by_cases hu : blockSieveUpperSupport J h n
  · rw [blockSieveLowerCoefficient, block_sieve_correction_coefficient_eq_zero_of_upper hu, sub_zero]
    exact abs_block_sieve_upper_coefficient_le_one J h n
  · have hz : blockSieveUpperCoefficient J h n = 0 :=
      not_ne_iff.mp (fun hn => hu ((block_sieve_upper_coefficient_ne_zero_iff J h n).mp hn))
    rw [blockSieveLowerCoefficient, hz, zero_sub, abs_neg]
    exact abs_block_sieve_correction_coefficient_le_one J h n
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def blockSieveOccupancy {G α : Type*} [DecidableEq α]
    (B : G → Finset α) (S : Finset α) (g : G) : ℕ := (S ∩ B g).card
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def blockSieveSubsetUpperCoefficient {G α : Type*} [DecidableEq α]
    (J : Finset G) (B : G → Finset α) (h : G → ℕ) (S : Finset α) : ℝ :=
  if S ⊆ J.biUnion B then blockSieveUpperCoefficient J h (blockSieveOccupancy B S) else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def blockSieveSubsetCorrectionAt {G α : Type*} [DecidableEq α]
    (J : Finset G) (B : G → Finset α) (h : G → ℕ) (j : G) (S : Finset α) : ℝ :=
  if S ⊆ J.biUnion B then blockSieveCorrectionAt J h (blockSieveOccupancy B S) j else 0
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def blockSieveSubsetLowerCoefficient {G α : Type*} [DecidableEq α]
    (J : Finset G) (B : G → Finset α) (h : G → ℕ) (S : Finset α) : ℝ :=
  if S ⊆ J.biUnion B then blockSieveLowerCoefficient J h (blockSieveOccupancy B S) else 0
section
variable
  {G α : Type*}
  [sharedInstance1 : DecidableEq α]
  (J : Finset G)
  (B : G → Finset α)
include G α sharedInstance1 J B
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_sieve_subset_lower_coefficient_eq  (h : G → ℕ) (S : Finset α) :
    blockSieveSubsetLowerCoefficient J B h S = blockSieveSubsetUpperCoefficient J B h S -
      ∑ j ∈ J, blockSieveSubsetCorrectionAt J B h j S := by
  classical
  by_cases hs : S ⊆ J.biUnion B <;>
    simp [blockSieveSubsetLowerCoefficient, blockSieveSubsetUpperCoefficient,
      blockSieveSubsetCorrectionAt, blockSieveLowerCoefficient, blockSieveCorrectionCoefficient, hs]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem abs_block_sieve_subset_upper_coefficient_le_one  (h : G → ℕ) (S : Finset α) :
    |blockSieveSubsetUpperCoefficient J B h S| ≤ 1 := by
  classical
  unfold blockSieveSubsetUpperCoefficient
  split_ifs
  · exact abs_block_sieve_upper_coefficient_le_one _ _ _
  · norm_num
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem abs_block_sieve_subset_correction_sum_le_one  (h : G → ℕ) (S : Finset α) :
    |∑ j ∈ J, blockSieveSubsetCorrectionAt J B h j S| ≤ 1 := by
  classical
  by_cases hs : S ⊆ J.biUnion B
  · simpa only [blockSieveSubsetCorrectionAt, if_pos hs, blockSieveCorrectionCoefficient] using
      abs_block_sieve_correction_coefficient_le_one J h (blockSieveOccupancy B S)
  · simp [blockSieveSubsetCorrectionAt, hs]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem abs_block_sieve_subset_lower_coefficient_le_one  (h : G → ℕ) (S : Finset α) :
    |blockSieveSubsetLowerCoefficient J B h S| ≤ 1 := by
  classical
  unfold blockSieveSubsetLowerCoefficient
  split_ifs
  · exact abs_block_sieve_lower_coefficient_le_one _ _ _
  · norm_num
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_sieve_subset_upper_coefficient_ne_zero_iff  (h : G → ℕ) (S : Finset α) :
    blockSieveSubsetUpperCoefficient J B h S ≠ 0 ↔
      S ⊆ J.biUnion B ∧ blockSieveUpperSupport J h (blockSieveOccupancy B S) := by
  classical
  by_cases hs : S ⊆ J.biUnion B <;>
    simp_all [blockSieveSubsetUpperCoefficient, block_sieve_upper_coefficient_ne_zero_iff]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_sieve_subset_correction_at_ne_zero_iff  (h : G → ℕ) (j : G) (S : Finset α) :
    blockSieveSubsetCorrectionAt J B h j S ≠ 0 ↔
      S ⊆ J.biUnion B ∧ blockSieveCorrectionSupport J h (blockSieveOccupancy B S) j := by
  classical
  by_cases hs : S ⊆ J.biUnion B <;>
    simp_all [blockSieveSubsetCorrectionAt, block_sieve_correction_at_ne_zero_iff]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_sieve_subset_lower_coefficient_ne_zero_iff  (h : G → ℕ) (S : Finset α) :
    blockSieveSubsetLowerCoefficient J B h S ≠ 0 ↔ S ⊆ J.biUnion B ∧
      (blockSieveUpperSupport J h (blockSieveOccupancy B S) ∨
        ∃! j, blockSieveCorrectionSupport J h (blockSieveOccupancy B S) j) := by
  classical
  by_cases hs : S ⊆ J.biUnion B <;>
    simp_all [blockSieveSubsetLowerCoefficient, block_sieve_lower_coefficient_ne_zero_iff]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_sieve_occupancy_sum_eq_card  (S : Finset α)
    (hdisj : (J : Set G).PairwiseDisjoint B) (hs : S ⊆ J.biUnion B) :
    (∑ g ∈ J, blockSieveOccupancy B S g) = S.card := by
  classical
  have he : J.biUnion (fun g => S ∩ B g) = S := by
    ext p
    simp only [mem_biUnion, mem_inter]
    constructor
    · rintro ⟨g, _, hp, _⟩
      exact hp
    · intro hp
      obtain ⟨g, hg, hpg⟩ := mem_biUnion.mp (hs hp)
      exact ⟨g, hg, hp, hpg⟩
  have hd : (J : Set G).PairwiseDisjoint (fun g => S ∩ B g) := by
    intro i hi j hj hij
    exact (hdisj hi hj hij).mono inter_subset_right inter_subset_right
  calc
    _ = (J.biUnion (fun g => S ∩ B g)).card := (card_biUnion hd).symm
    _ = S.card := congrArg Finset.card he
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_sieve_subset_upper_coefficient_eq  (h : G → ℕ) (S : Finset α)
    (hdisj : (J : Set G).PairwiseDisjoint B) (hs : S ⊆ J.biUnion B)
    (hu : blockSieveUpperSupport J h (blockSieveOccupancy B S)) :
    blockSieveSubsetUpperCoefficient J B h S = (-1 : ℝ)^S.card := by
  classical
  simp only [blockSieveSubsetUpperCoefficient, if_pos hs, blockSieveUpperCoefficient,
    if_pos hu, block_sieve_occupancy_sum_eq_card J B S hdisj hs]
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_sieve_subset_weighted_expansion {G α : Type*} [DecidableEq α]
    (J : Finset G) (B : G → Finset α) (h : G → ℕ) (w : Finset α → ℝ) :
    (∑ S ∈ (J.biUnion B).powerset, blockSieveSubsetLowerCoefficient J B h S * w S) =
      (∑ S ∈ (J.biUnion B).powerset, blockSieveSubsetUpperCoefficient J B h S * w S) -
        ∑ j ∈ J, ∑ S ∈ (J.biUnion B).powerset, blockSieveSubsetCorrectionAt J B h j S * w S := by
  simp_rw [block_sieve_subset_lower_coefficient_eq, sub_mul, sum_sub_distrib, sum_mul]
  rw [sum_comm]
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_sieve_model_product_upper {G : Type*} (s : Finset G)
    (a e u : G → ℝ) (ha : ∀ g ∈ s, 0 < a g)
    (hu : ∀ g ∈ s, 0 ≤ u g) (hub : ∀ g ∈ s, u g ≤ a g + e g) :
    (∏ g ∈ s, u g) ≤ (∏ g ∈ s, a g) * Real.exp (∑ g ∈ s, e g / a g) := by
  calc
    _ ≤ ∏ g ∈ s, a g * Real.exp (e g / a g) := by
      apply prod_le_prod₀ hu
      intro g hg
      apply (hub g hg).trans
      have h := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (e g / a g)) (ha g hg).le
      have he : a g * (e g / a g + 1) = a g + e g := by
        field_simp [(ha g hg).ne']; ring
      rwa [he] at h
    _ = _ := by rw [prod_mul_distrib, Real.exp_sum]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_sieve_model_correction_upper {G : Type*} [DecidableEq G]
    (s : Finset G) (a e u : G → ℝ) (ha : ∀ g ∈ s, 0 < a g)
    (he : ∀ g ∈ s, 0 ≤ e g) (hu : ∀ g ∈ s, 0 ≤ u g)
    (hub : ∀ g ∈ s, u g ≤ a g + e g) :
    (∑ j ∈ s, e j * ∏ g ∈ s.erase j, u g) ≤
      (∏ g ∈ s, a g) * (∑ g ∈ s, e g / a g) *
        Real.exp (∑ g ∈ s, e g / a g) := by
  have hterm : ∀ j ∈ s,
      e j * (∏ g ∈ s.erase j, u g) ≤
        (∏ g ∈ s, a g) * (e j / a j) * Real.exp (∑ g ∈ s, e g / a g) := by
    intro j hj
    have hprod := block_sieve_model_product_upper (s.erase j) a e u
      (fun g hg => ha g (mem_of_mem_erase hg))
      (fun g hg => hu g (mem_of_mem_erase hg))
      (fun g hg => hub g (mem_of_mem_erase hg))
    have hsum : (∑ g ∈ s.erase j, e g / a g) ≤ ∑ g ∈ s, e g / a g := by
      apply sum_le_sum_of_subset_of_nonneg (erase_subset j s)
      intro g hg _
      exact div_nonneg (he g hg) (ha g hg).le
    have hid : e j * (∏ g ∈ s.erase j, a g) = (∏ g ∈ s, a g) * (e j / a j) := by
      rw [← prod_erase_mul s a hj]
      field_simp [(ha j hj).ne']
    calc
      _ ≤ e j * ((∏ g ∈ s.erase j, a g) * Real.exp (∑ g ∈ s.erase j, e g / a g)) :=
        mul_le_mul_of_nonneg_left hprod (he j hj)
      _ ≤ e j * ((∏ g ∈ s.erase j, a g) * Real.exp (∑ g ∈ s, e g / a g)) := by
        apply mul_le_mul_of_nonneg_left _ (he j hj)
        exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsum)
          (prod_nonneg (fun g hg => (ha g (mem_of_mem_erase hg)).le))
      _ = _ := by rw [← mul_assoc, hid]
  calc
    _ ≤ ∑ j ∈ s, (∏ g ∈ s, a g) * (e j / a j) * Real.exp (∑ g ∈ s, e g / a g) :=
      sum_le_sum hterm
    _ = _ := by rw [← sum_mul, ← mul_sum]
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem factorial_term_le_exp_decay {C : ℝ} (hC : 0 ≤ C) (n : ℕ) :
    C^n / (n.factorial : ℝ) ≤
      Real.exp (C * Real.exp 1) * Real.exp (-(n : ℝ)) := by
  have hexp : (Real.exp 1)^n * Real.exp (-(n : ℝ)) = 1 := by
    rw [← Real.exp_nat_mul, mul_one, ← Real.exp_add]
    simp
  calc
    C^n / (n.factorial : ℝ) =
        ((C * Real.exp 1)^n / (n.factorial : ℝ)) * Real.exp (-(n : ℝ)) := by
      rw [mul_pow]
      calc
        _ = (C^n / (n.factorial : ℝ)) *
            ((Real.exp 1)^n * Real.exp (-(n : ℝ))) := by rw [hexp, mul_one]
        _ = _ := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right
      (Real.pow_div_factorial_le_exp (C * Real.exp 1)
        (mul_nonneg hC (Real.exp_pos _).le) n)
      (Real.exp_pos _).le
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_sum_exp_neg_nat_le (J : Finset ℕ) :
    (∑ j ∈ J, Real.exp (-(j : ℝ))) ≤ (1 - Real.exp (-1))⁻¹ := by
  have hlt : Real.exp (-1) < 1 := Real.exp_lt_one_iff.mpr (by norm_num)
  have hs := hasSum_geometric_of_lt_one (Real.exp_pos (-1)).le hlt
  calc
    (∑ j ∈ J, Real.exp (-(j : ℝ))) = ∑ j ∈ J, (Real.exp (-1))^j := by
      apply sum_congr rfl
      intro j _
      rw [← Real.exp_nat_mul, mul_neg_one]
    _ ≤ ∑' j : ℕ, (Real.exp (-1))^j :=
      hs.summable.sum_le_tsum J (fun _ _ => by positivity)
    _ = _ := hs.tsum_eq
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_sieve_factorial_tail_bound {C : ℝ} (hC : 0 ≤ C)
    {h : ℕ} (hh : 1 ≤ h) (J : Finset ℕ) :
    (∑ j ∈ J, C^((j + 1)*h + 1) / (((j + 1)*h + 1).factorial : ℝ)) ≤
      (Real.exp (C * Real.exp 1) / (1 - Real.exp (-1))) * Real.exp (-(h : ℝ)) := by
  have hterm (j : ℕ) :
      C^((j + 1)*h + 1) / (((j + 1)*h + 1).factorial : ℝ) ≤
        (Real.exp (C * Real.exp 1) * Real.exp (-(h : ℝ))) *
          Real.exp (-(j : ℝ)) := by
    have hn : h + j ≤ (j + 1)*h + 1 := by nlinarith
    have hn' : (h : ℝ) + j ≤ (((j + 1)*h + 1 : ℕ) : ℝ) := by exact_mod_cast hn
    calc
      _ ≤ Real.exp (C * Real.exp 1) *
          Real.exp (-((((j + 1)*h + 1 : ℕ) : ℝ))) := factorial_term_le_exp_decay hC _
      _ ≤ Real.exp (C * Real.exp 1) * Real.exp (-(h : ℝ) - (j : ℝ)) := by
        apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
        apply Real.exp_le_exp.mpr
        linarith
      _ = _ := by rw [sub_eq_add_neg, Real.exp_add]; ring
  calc
    _ ≤ ∑ j ∈ J, (Real.exp (C * Real.exp 1) * Real.exp (-(h : ℝ))) *
        Real.exp (-(j : ℝ)) := sum_le_sum (fun j _ => hterm j)
    _ = (Real.exp (C * Real.exp 1) * Real.exp (-(h : ℝ))) *
        (∑ j ∈ J, Real.exp (-(j : ℝ))) := (mul_sum ..).symm
    _ ≤ (Real.exp (C * Real.exp 1) * Real.exp (-(h : ℝ))) *
        (1 - Real.exp (-1))⁻¹ :=
      mul_le_mul_of_nonneg_left (finite_sum_exp_neg_nat_le J) (by positivity)
    _ = _ := by ring
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_sieve_dyadic_degree_sum (J : Finset ℕ) (h : ℕ) :
    (∑ j ∈ J, (((j + 1) * h + 1 : ℕ) : ℝ) / (2 : ℝ)^j) ≤ 4 * (h : ℝ) + 2 := by
  have hg : HasSum (fun j : ℕ => (1/2 : ℝ)^j) 2 := by
    convert! hasSum_geometric_of_lt_one (by norm_num : (0 : ℝ) ≤ 1/2)
      (by norm_num : (1/2 : ℝ) < 1) using 1; norm_num
  have hn : HasSum (fun j : ℕ => (j : ℝ) * (1/2 : ℝ)^j) 2 := by
    convert! hasSum_coe_mul_geometric_of_norm_lt_one
      (by norm_num : ‖(1/2 : ℝ)‖ < 1) using 1; norm_num
  have hall : HasSum (fun j : ℕ => (((j + 1) * h + 1 : ℕ) : ℝ) / (2 : ℝ)^j)
      (4 * (h : ℝ) + 2) := by
    convert! ((hn.add hg).mul_left (h : ℝ)).add hg using 1
    · ext j
      simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_one, div_pow, one_pow]
      ring
    · ring
  exact (hall.summable.sum_le_tsum J (fun j _ => by positivity)).trans_eq hall.tsum_eq
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_sieve_weighted_degree_sum (J : Finset ℕ) (h : ℕ) (n : ℕ → ℕ)
    (hn : ∀ j ∈ J, n j ≤ (j + 1) * h + 1) :
    (∑ j ∈ J, (n j : ℝ) / (2 : ℝ)^j) ≤ 4 * (h : ℝ) + 2 := by
  apply le_trans _ (block_sieve_dyadic_degree_sum J h)
  exact sum_le_sum (fun j hj => div_le_div_of_nonneg_right
    (Nat.cast_le.mpr (hn j hj)) (by positivity))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem block_sieve_log_product_level {ι : Type*} [DecidableEq ι]
    (J : Finset ℕ) (B : ℕ → Finset ι) (x : ι → ℝ) (h : ℕ) {z : ℝ}
    (hz : 1 ≤ z) (hdisj : (J : Set ℕ).PairwiseDisjoint B)
    (hpos : ∀ j ∈ J, ∀ p ∈ B j, 0 < x p)
    (hsize : ∀ j ∈ J, ∀ p ∈ B j, Real.log (x p) ≤ Real.log z / (2 : ℝ)^j)
    (hcard : ∀ j ∈ J, (B j).card ≤ (j + 1) * h + 1) :
    (∏ p ∈ J.biUnion B, x p) ≤ z^(4 * (h : ℝ) + 2) := by
  have hz0 : 0 < z := zero_lt_one.trans_le hz
  have hprodpos : 0 < ∏ p ∈ J.biUnion B, x p := by
    apply prod_pos
    intro p hp
    obtain ⟨j, hj, hp⟩ := mem_biUnion.mp hp
    exact hpos j hj p hp
  have hlog : Real.log (∏ p ∈ J.biUnion B, x p) ≤ (4 * (h : ℝ) + 2) * Real.log z := by
    rw [prod_biUnion hdisj, Real.log_prod (fun j hj => ne_of_gt (prod_pos (hpos j hj)))]
    calc
      _ = ∑ j ∈ J, ∑ p ∈ B j, Real.log (x p) := by
        apply sum_congr rfl
        intro j hj
        exact Real.log_prod (fun p hp => ne_of_gt (hpos j hj p hp))
      _ ≤ ∑ j ∈ J, ((B j).card : ℝ) * (Real.log z / (2 : ℝ)^j) := by
        apply sum_le_sum
        intro j hj
        exact (sum_le_sum (hsize j hj)).trans_eq (by simp)
      _ = (∑ j ∈ J, ((B j).card : ℝ) / (2 : ℝ)^j) * Real.log z := by
        rw [sum_mul]
        apply sum_congr rfl
        intro j _
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right
        (block_sieve_weighted_degree_sum J h (fun j => (B j).card) hcard) (Real.log_nonneg hz)
  rw [← Real.exp_log hprodpos, Real.rpow_def_of_pos hz0]
  exact Real.exp_le_exp.mpr (by simpa only [mul_comm (Real.log z)] using hlog)
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def subsetPolynomial {ι : Type*} (P : Finset ι)
    (a : Finset ι → ℝ) (x : ι → ℝ) : ℝ :=
  ∑ S ∈ P.powerset, a S * ∏ p ∈ S, x p
section
variable
  {ι Ω : Type*}
  (P : Finset ι)
  (T : Finset Ω)
  (a r : Finset ι → ℝ)
  (μ : Ω → ℝ)
  (x : Ω → ι → ℝ)
  (g : ι → ℝ)
  (X : ℝ)
include ι Ω P T a r μ x g X
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem subset_polynomial_average_identity
    (hmoment : ∀ S ∈ P.powerset,
      (∑ t ∈ T, μ t * ∏ p ∈ S, x t p) = X * (∏ p ∈ S, g p) + r S) :
    (∑ t ∈ T, μ t * subsetPolynomial P a (x t)) - X * subsetPolynomial P a g =
      ∑ S ∈ P.powerset, a S * r S := by
  have heq : (∑ t ∈ T, μ t * subsetPolynomial P a (x t)) =
      ∑ S ∈ P.powerset, a S * (∑ t ∈ T, μ t * ∏ p ∈ S, x t p) := by
    simp only [subsetPolynomial, mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro S _
    apply sum_congr rfl
    intro t _
    ring
  rw [heq]
  have hmainsum : (∑ S ∈ P.powerset, a S * (∑ t ∈ T, μ t * ∏ p ∈ S, x t p)) =
      ∑ S ∈ P.powerset, a S * (X * (∏ p ∈ S, g p) + r S) := by
    apply sum_congr rfl
    intro S hS
    rw [hmoment S hS]
  rw [hmainsum]
  simp only [subsetPolynomial, mul_add, sum_add_distrib, mul_sum]
  have hmain : (∑ S ∈ P.powerset, a S * (X * ∏ p ∈ S, g p)) =
      ∑ S ∈ P.powerset, X * (a S * ∏ p ∈ S, g p) := by
    apply sum_congr rfl
    intro S _
    ring
  rw [hmain]
  ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem subset_polynomial_average_error
    (ha : ∀ S ∈ P.powerset, |a S| ≤ 1)
    (hmoment : ∀ S ∈ P.powerset,
      (∑ t ∈ T, μ t * ∏ p ∈ S, x t p) = X * (∏ p ∈ S, g p) + r S) :
    |(∑ t ∈ T, μ t * subsetPolynomial P a (x t)) - X * subsetPolynomial P a g| ≤
      ∑ S ∈ P.powerset, if a S = 0 then 0 else |r S| := by
  classical
  rw [subset_polynomial_average_identity P T a r μ x g X hmoment]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro S hS
  by_cases hzero : a S = 0
  · simp [hzero]
  · rw [if_neg hzero, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (ha S hS)
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem subset_polynomial_sandwich_transfer {ι Ω : Type*}
    (P : Finset ι) (T : Finset Ω) (a b : Finset ι → ℝ)
    (μ F : Ω → ℝ) (x : Ω → ι → ℝ) (g : ι → ℝ) (X A E R : ℝ)
    (hμ : ∀ t ∈ T, 0 ≤ μ t) (hX : 0 ≤ X)
    (hpoint : ∀ t ∈ T, subsetPolynomial P b (x t) ≤ F t ∧
      F t ≤ subsetPolynomial P a (x t))
    (hmodela : |subsetPolynomial P a g - A| ≤ E)
    (hmodelb : |subsetPolynomial P b g - A| ≤ E)
    (herra : |(∑ t ∈ T, μ t * subsetPolynomial P a (x t)) - X * subsetPolynomial P a g| ≤ R)
    (herrb : |(∑ t ∈ T, μ t * subsetPolynomial P b (x t)) - X * subsetPolynomial P b g| ≤ R) :
    |(∑ t ∈ T, μ t * F t) - X * A| ≤ X * E + R := by
  have hlo : (∑ t ∈ T, μ t * subsetPolynomial P b (x t)) ≤ ∑ t ∈ T, μ t * F t :=
    sum_le_sum (fun t ht => mul_le_mul_of_nonneg_left (hpoint t ht).1 (hμ t ht))
  have hhi : (∑ t ∈ T, μ t * F t) ≤ ∑ t ∈ T, μ t * subsetPolynomial P a (x t) :=
    sum_le_sum (fun t ht => mul_le_mul_of_nonneg_left (hpoint t ht).2 (hμ t ht))
  have hma := mul_le_mul_of_nonneg_left (abs_le.mp hmodela).2 hX
  have hmb := mul_le_mul_of_nonneg_left (abs_le.mp hmodelb).1 hX
  apply abs_le.mpr
  constructor <;> nlinarith [(abs_le.mp herra).2, (abs_le.mp herrb).1]
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def physicalResidueAbsoluteHit {G : Type*} {P : G → Finset ℕ} {n : ℕ}
    (a : Fin (n + 1) → ℤ) (g : G) (p : ↥(P g)) (j : ℕ) : ZMod p.val :=
  -(a (globalBirthFiniteIndex n j) : ZMod p.val)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_residue_absolute_hit_step {G : Type*} {P : G → Finset ℕ} {n : ℕ}
    (a : Fin (n + 1) → ℤ) (g : G) (j : Fin n) (p : ↥(P g)) :
    physicalResidueAbsoluteHit a g p (j.val + 1) - physicalResidueAbsoluteHit a g p j.val =
      physicalGroupPhaseDelta (a j.castSucc) (a j.succ) g p := by
  unfold physicalResidueAbsoluteHit
  rw [show globalBirthFiniteIndex n (j.val + 1) = j.succ from global_birth_finite_index_at j.succ]
  rw [show globalBirthFiniteIndex n j.val = j.castSucc from global_birth_finite_index_at j.castSucc]
  exact (physical_group_phase_delta_eq_hit_difference _ _ g p).symm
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
variable
  (hlist : ∀ j : Fin n, physicalListAdmissible (C j) (aux j)
    (physicalPermuteLabels (σ j) (L j.castSucc))
    (physicalPermuteLabels (τ j) (L j.succ)))
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h))) (g : G)
  (hk : ∀ j : Fin n, ∀ s, ¬ ((L j.castSucc g s).val : ℤ) ∣ k j)
  (β : ↥(P g) → ℝ) (η : Fin (n + 1) → ℝ) (V ρ : ℝ) (hV : V ≠ 0) (cap : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalResidueCappedVisitKernel (j : ℕ) :
    ((p : ↥(P g)) → GhostPhaseState (ZMod p.val)) →
    ((p : ↥(P g)) → GhostPhaseState (ZMod p.val)) → ℝ :=
  ghostPhaseCappedDampedVisit
    (globalBirthFiniteActivity (physicalGroupBareFiniteActivity L g) j) (fun _ => 0)
    (fun _ => η (globalBirthFiniteIndex n j)) β (fun _ => ρ) cap
variable [∀ p : ↥(P g), NeZero p.val]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalResidueCappedMovingEdgeKernel (j : ℕ) :
    ((p : ↥(P g)) → GhostPhaseState (ZMod p.val)) →
    ((p : ↥(P g)) → GhostPhaseState (ZMod p.val)) → ℝ :=
  ghostPhaseCappedDampedMovingEdge
    (globalBirthFiniteActivity (physicalGroupBareFiniteActivity L g) (j + 1))
    (globalBirthFiniteActivity (physicalGroupBareFiniteActivity L g) j)
    (fun p => physicalResidueAbsoluteHit a g p (j + 1) - physicalResidueAbsoluteHit a g p j)
    β (fun _ => V) (fun _ => ρ) (fun _ => ρ) cap
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [Fintype G] in
theorem physical_residue_visit_kernel_to_real (j : Fin (n + 1))
    (z w : (p : ↥(P g)) → GhostPhaseState (ZMod p.val)) :
    globalBirthRawStepKernel (physicalGroupBareFiniteVisit L g β η V ρ hV cap j) z w =
      (physicalResidueCappedVisitKernel L g β η ρ cap j.val z w : ℂ) := by
  unfold physicalResidueCappedVisitKernel
  rw [global_birth_finite_activity_at, global_birth_finite_index_at]
  change globalBirthRawStepKernel (.visit (a := physicalGroupPhaseActivity (L j) g)
    (fun _ => 0) β (η j) V ρ hV cap) z w = _
  rw [global_birth_raw_step_kernel_visit]
  unfold ghostPhaseCappedDampedVisit
  split_ifs <;> rfl
end ResiduePath
end
section
open Finset
section Groups
variable {G : Type*} [Fintype G] {P : G → Type*} [∀ g, Fintype (P g)]
  {R : (g : G) → P g → Type*} [∀ g p, DecidableEq (R g p)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_grouped_capped_visit
    (a : (g : G) → P g → Bool) (h : (g : G) → (p : P g) → R g p)
    (η β ρ : (g : G) → P g → ℝ) (cap : ℕ)
    (z w : (g : G) → (p : P g) → GhostPhaseState (R g p)) :
    (if (∑ g, (ghostPhasePendingSupport (z g)).card) ≤ cap then
      ∏ g, ghostPhaseCappedDampedVisit (a g) (h g) (η g) (β g) (ρ g) cap (z g) (w g)
    else 0) =
    ghostPhaseCappedDampedVisit (fun p : Σ g, P g => a p.1 p.2)
      (fun p => h p.1 p.2) (fun p => η p.1 p.2) (fun p => β p.1 p.2)
      (fun p => ρ p.1 p.2) cap (globalBirthFlattenPhase z) (globalBirthFlattenPhase w) := by
  classical
  unfold ghostPhaseCappedDampedVisit
  rw [global_birth_flatten_pending_card]
  split_ifs with hz
  · rw [Fintype.prod_sigma]
    apply prod_congr rfl
    intro g _
    have hg : (ghostPhasePendingSupport (z g)).card ≤ cap :=
      (single_le_sum (fun i _ => Nat.zero_le _) (mem_univ g)).trans hz
    rw [if_pos hg]
    rfl
  · rfl
variable [∀ g p, AddGroup (R g p)] [∀ g p, Fintype (R g p)]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem ghost_phase_grouped_capped_moving_edge
    (atgt asrc : (g : G) → P g → Bool) (δ : (g : G) → (p : P g) → R g p)
    (β V ρtgt ρsrc : (g : G) → P g → ℝ) (cap : ℕ)
    (z w : (g : G) → (p : P g) → GhostPhaseState (R g p)) :
    (if (∑ g, (ghostPhasePendingSupport (z g)).card) ≤ cap then
      ∏ g, ghostPhaseCappedDampedMovingEdge (atgt g) (asrc g) (δ g) (β g) (V g)
        (ρtgt g) (ρsrc g) cap (z g) (w g)
    else 0) =
    ghostPhaseCappedDampedMovingEdge (fun p : Σ g, P g => atgt p.1 p.2)
      (fun p => asrc p.1 p.2) (fun p => δ p.1 p.2) (fun p => β p.1 p.2)
      (fun p => V p.1 p.2) (fun p => ρtgt p.1 p.2) (fun p => ρsrc p.1 p.2)
      cap (globalBirthFlattenPhase z) (globalBirthFlattenPhase w) := by
  classical
  unfold ghostPhaseCappedDampedMovingEdge
  rw [global_birth_flatten_pending_card]
  split_ifs with hz
  · rw [Fintype.prod_sigma]
    apply prod_congr rfl
    intro g _
    have hg : (ghostPhasePendingSupport (z g)).card ≤ cap :=
      (single_le_sum (fun i _ => Nat.zero_le _) (mem_univ g)).trans hz
    rw [if_pos hg]
    rfl
  · rfl
end Groups
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def globalBirthFlattenEquiv {G : Type*} {P : G → Type*}
    {R : (g : G) → P g → Type*} :
    ((g : G) → (p : P g) → GhostPhaseState (R g p)) ≃
      ((p : Σ g, P g) → GhostPhaseState (R p.1 p.2)) where
  toFun z p := z p.1 p.2
  invFun z g p := z ⟨g, p⟩
  left_inv _z := rfl
  right_inv _z := rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_alternating_pairing_fixed_equiv {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (G E : ℕ → X → X → ℝ) (f q : X → ℝ) (n : ℕ) :
    finiteAlternatingPairing
      (fun j y z => G j (e.symm y) (e.symm z))
      (fun j y z => E j (e.symm y) (e.symm z))
      (fun y => f (e.symm y)) (fun y => q (e.symm y)) n =
    finiteAlternatingPairing G E f q n := by
  have hK : finiteAlternatingKernel
      (fun j y z => G j (e.symm y) (e.symm z))
      (fun j y z => E j (e.symm y) (e.symm z)) =
      (fun j y z => finiteAlternatingKernel G E j (e.symm y) (e.symm z)) := by
    funext j y z
    unfold finiteAlternatingKernel
    split_ifs <;> rfl
  unfold finiteAlternatingPairing
  rw [hK, ← e.sum_comp]
  apply sum_congr rfl
  intro x _
  dsimp only
  rw [Equiv.symm_apply_apply]
  exact congrArg (q x * ·) (finite_path_action_conjugate (fun _ => e)
    (finiteAlternatingKernel G E) f (2 * n + 1) x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem complex_trace_eq_real_alternating_equiv {X Y : Type*} [Fintype X] [Fintype Y]
    (e : X ≃ Y) (G E : ℕ → Y → Y → ℝ) (K : ℕ → X → X → ℂ)
    (f q : Y → ℝ) (n : ℕ)
    (hK : ∀ j < 2 * n + 1, ∀ z w,
      K j z w = ((finiteAlternatingKernel G E j (e z) (e w) : ℝ) : ℂ)) :
    (∑ x : Fin (2 * n + 2) → X,
      (q (e (x (Fin.last (2 * n + 1)))) : ℂ) *
        ((f (e (x 0)) : ℂ) * ∏ j : Fin (2 * n + 1), K j.val (x j.succ) (x j.castSucc))) =
      (finiteAlternatingPairing G E f q n : ℂ) := by
  have h := complex_trace_eq_real_alternating
    (fun j z w => G j (e z) (e w)) (fun j z w => E j (e z) (e w)) K
    (fun x => f (e x)) (fun x => q (e x)) n (by
      intro j hj z w
      by_cases hp : j % 2 = 0
      · simpa only [finiteAlternatingKernel, hp, ite_true] using hK j hj z w
      · simpa only [finiteAlternatingKernel, hp, ite_false] using hK j hj z w)
  rw [h]
  exact congrArg (fun r : ℝ => (r : ℂ))
    (finite_alternating_pairing_fixed_equiv e.symm G E f q n)
end
section
open Finset
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem fin_tensor_row_events (n : ℕ) {S T : Fin n → Type*}
    (E : (g : Fin n) → S g → Type*) [∀ g s, Fintype (E g s)]
    (target : ∀ g s, E g s → T g) (weight : ∀ g s, E g s → ℂ)
    (F : ((g : Fin n) → T g) → ℂ) (s : (g : Fin n) → S g) :
    finTensorRow n (fun g G x => ∑ e : E g x, weight g x e * G (target g x e)) F s =
      ∑ e : (g : Fin n) → E g (s g),
        (∏ g, weight g (s g) (e g)) * F (fun g => target g (s g) (e g)) := by
  classical
  induction n with
  | zero =>
      simp only [finTensorRow, Fintype.prod_empty, one_mul, Fintype.sum_unique]
      exact congrArg F (Subsingleton.elim _ _)
  | succ n ih =>
      simp only [finTensorRow, ih, mul_sum]
      rw [← (Fin.consEquiv (fun g => E g (s g))).sum_comp]
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro t _
      apply sum_congr rfl
      intro u _
      simp only [Fin.consEquiv, Equiv.coe_fn_mk, Fin.prod_univ_succ, Fin.tail]
      rw [mul_assoc]
      congr 1
      congr 1
      apply congrArg F
      funext g
      refine Fin.cases ?_ (fun j => ?_) g <;> rfl
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def activeTupleSplit {P : Type*} {M : ℕ} (S : Finset (Fin M)) :
    (Fin M → P) ≃ (Fin S.card → P) × (Fin Sᶜ.card → P) where
  toFun x := (fun j => x (S.equivFin.symm j), fun j => x (Sᶜ.equivFin.symm j))
  invFun y i := if h : i ∈ S then y.1 (S.equivFin ⟨i, h⟩)
    else y.2 (Sᶜ.equivFin ⟨i, mem_compl.mpr h⟩)
  left_inv x := by
    funext i
    by_cases h : i ∈ S <;> simp [h]
  right_inv y := by
    apply Prod.ext
    · funext j
      have h : (S.equivFin.symm j).val ∈ S := (S.equivFin.symm j).property
      simp [h]
    · funext j
      have h : (Sᶜ.equivFin.symm j).val ∉ S := mem_compl.mp (Sᶜ.equivFin.symm j).property
      simp [h]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem activeTupleSplit_weight {P : Type*} {M : ℕ} (S : Finset (Fin M))
    (μ : P → ℝ) (x : Fin M → P) :
    (∏ i, μ (x i)) =
      (∏ i, μ ((activeTupleSplit S x).1 i)) * (∏ i, μ ((activeTupleSplit S x).2 i)) := by
  have h : (∏ i : ↥S, μ (x i)) * (∏ i : ↥Sᶜ, μ (x i)) = ∏ i, μ (x i) := by
    rw [prod_coe_sort S (fun i => μ (x i)), prod_coe_sort Sᶜ (fun i => μ (x i))]
    exact prod_mul_prod_compl S (fun i => μ (x i))
  rw [← h]
  congr 1
  · exact (Equiv.prod_comp S.equivFin.symm (fun i : ↥S => μ (x i))).symm
  · exact (Equiv.prod_comp Sᶜ.equivFin.symm (fun i : ↥Sᶜ => μ (x i))).symm
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def activeMemorySplit {P Z : Type*} {M : ℕ}
    (S : Finset (Fin M)) (B : ℕ) :
    BoundedOrderedState P Z M B ≃
      (Fin S.card → P) × BoundedOrderedState P Z Sᶜ.card B :=
  (Equiv.prodCongr (activeTupleSplit S) (Equiv.refl (BoundedOrderedTuple Z B))).trans
    (Equiv.prodAssoc _ _ _)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem activeMemorySplit_weight {P Z : Type*} {M : ℕ}
    (S : Finset (Fin M)) (B : ℕ) (μ : P → ℝ) (ν : Z → ℝ)
    (x : BoundedOrderedState P Z M B) :
    boundedOrderedStateWeight μ ν x =
      (∏ i, μ ((activeMemorySplit S B x).1 i)) *
        boundedOrderedStateWeight μ ν (activeMemorySplit S B x).2 := by
  change (∏ i, μ (x.1 i)) * boundedOrderedMemoryWeight ν x.2 =
    (∏ i, μ ((activeTupleSplit S x.1).1 i)) *
      ((∏ i, μ ((activeTupleSplit S x.1).2 i)) * boundedOrderedMemoryWeight ν x.2)
  rw [activeTupleSplit_weight S μ x.1]
  exact mul_assoc _ _ _
end
section
open Finset Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
def equivFiberSlice {X C Y : Type*} (e : X ≃ C × Y) (f : X → ℂ) (c : C) (y : Y) : ℂ :=
  f (e.symm (c, y))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_energy_equiv_fibers {X C Y : Type*}
    [Fintype X] [Fintype C] [Fintype Y]
    (e : X ≃ C × Y) (W : X → ℝ) (κ : C → ℝ) (μ : Y → ℝ)
    (hW : ∀ c y, W (e.symm (c, y)) = κ c * μ y) (f : X → ℂ) :
    finiteWeightedEnergy W f = finiteFiberEnergy κ (fun _ => μ) (equivFiberSlice e f) := by
  unfold finiteWeightedEnergy finiteFiberEnergy
  rw [← Equiv.sum_comp e.symm, Fintype.sum_prod_type]
  simp only [hW, finiteWeightedEnergy, equivFiberSlice, mul_sum, mul_assoc]
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def primeProductIdealKernel {I : Type*} [Fintype I] [DecidableEq I]
    (P : I → Finset ℕ) (V : I → ℝ) (Q : ℕ) (h : ℝ) (kept : Finset ℤ)
    (x y : ∀ j, P j) : ℂ :=
  finiteCellFrameKernel (finiteProductWeight (physicalLabelLaw V))
    (fun z => upperLogCell h (Real.log (∏ j, (z j).val : ℕ))) kept
    (fun t : BoundedPrimitiveCharacter Q => fun z =>
      star (boundedPrimitiveValue t ((∏ j, (z j).val : ℕ) : ZMod (boundedPrimitiveModulus t)))) x y
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_above_modulus_coprime {p q Q : ℕ} (hp : p.Prime)
    (hq : 0 < q) (hqQ : q ≤ Q) (hQp : Q < p) : p.Coprime q := by
  apply hp.coprime_iff_not_dvd.mpr
  intro hd
  have := Nat.le_of_dvd hq hd
  omega
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem bounded_primitive_smallness (Q : ℕ) {V C a ξ : ℝ}
    (hV : 0 < V) (hC : 0 < C) (ha : 2 ≤ a) (hQ : 0 < Q) (hξ : 0 < ξ)
    (hsmall : (Q * Q - 1 : ℕ) *
      (((C / V) * a ^ (-(1 : ℝ) / 32) *
        (1 + Real.log (Q * Q : ℕ) / Real.log a)) / ξ) ≤ 1) :
    (Fintype.card (BoundedPrimitiveCharacter Q) - 1 : ℕ) *
      (((C / V) * a ^ (-(1 : ℝ) / 32) *
        (1 + Real.log (Q * Q : ℕ) / Real.log a)) / ξ) ≤ 1 := by
  have hlog : 0 < Real.log a := Real.log_pos (by linarith)
  have hQ1 : (1 : ℝ) ≤ (Q * Q : ℕ) := by
    exact_mod_cast Nat.one_le_iff_ne_zero.mpr
      (Nat.mul_ne_zero (Nat.ne_of_gt hQ) (Nat.ne_of_gt hQ))
  have hδ : 0 ≤ ((C / V) * a ^ (-(1 : ℝ) / 32) *
      (1 + Real.log (Q * Q : ℕ) / Real.log a)) / ξ := by
    have := Real.log_nonneg hQ1
    positivity
  have hcard : (Fintype.card (BoundedPrimitiveCharacter Q) - 1 : ℕ) ≤ Q * Q - 1 :=
    Nat.sub_le_sub_right (bounded_primitive_character_card_le Q) 1
  exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) hδ).trans hsmall
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem prime_product_ideal_kernel_energy (hZ : PrimitiveZeroFreeHalfPlane) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : ℕ, 0 < Q →
      ∀ {I : Type*} [Fintype I] [DecidableEq I],
      ∀ (P : I → Finset ℕ) (V : I → ℝ) (i : I),
      (∀ j, 0 < V j) →
      (∀ j p, p ∈ P j → p.Prime ∧ Q < p) →
      (∀ j, ∑ p ∈ P j, 1 / (p : ℝ) = V j) →
      ∀ a b : ℝ, P i = primeBand a b → 2 ≤ a → 0 ≤ b →
      ∀ h ξ : ℝ, 0 < h → 0 < ξ → ∀ kept : Finset ℤ,
      (∀ d ∈ kept, ξ ≤ finiteCellMass (finiteProductWeight (physicalLabelLaw (P := P) V))
        (fun x => upperLogCell h (Real.log (∏ j, (x j).val : ℕ))) d) →
      (Q * Q - 1 : ℕ) *
        (((C / V i) * a ^ (-(1 : ℝ) / 32) *
          (1 + Real.log (Q * Q : ℕ) / Real.log a)) / ξ) ≤ 1 →
      ∀ f : (∀ j, P j) → ℂ,
        (∑ x, finiteProductWeight (physicalLabelLaw V) x *
          ‖∑ y, (finiteProductWeight (physicalLabelLaw V) y : ℂ) *
            primeProductIdealKernel P V Q h kept x y * f y‖ ^ 2) ≤
        4 * ∑ x, finiteProductWeight (physicalLabelLaw V) x * ‖f x‖ ^ 2 := by
  obtain ⟨C, hC, hbnd⟩ := prime_tuple_log_cell_kernel_energy hZ
  refine ⟨C, hC, ?_⟩
  intro Q hQ I _ _ P V i hV hp hmass a b hPi ha hb h ξ hh hξ kept hkept hsmall f
  have hs := bounded_primitive_smallness Q (hV i) hC ha hQ hξ hsmall
  change _ ≤ _
  unfold primeProductIdealKernel
  have test := hbnd (T := BoundedPrimitiveCharacter Q) boundedPrimitiveModulus boundedPrimitiveValue
    bounded_primitive_modulus_pos bounded_primitive_value_primitive
    (bounded_primitive_character_injective Q) Q hQ bounded_primitive_modulus_le
    P V i hV (fun j p h => (hp j p h).1.pos) hmass
    (fun t j p h => prime_above_modulus_coprime (hp j p h).1
      (bounded_primitive_modulus_pos t) (bounded_primitive_modulus_le t) (hp j p h).2)
    a b hPi ha hb h ξ hh hξ kept hkept hs f
  exact test
end
section
open scoped BigOperators Classical
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def finiteCoordinateAverage {I : Type*} [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] (μ : ∀ i, X i → ℝ) (i : I)
    (f : (∀ j, X j) → ℂ) : (∀ j, X j) → ℂ :=
  finiteCoordinateLift i (fun v _ => ∑ y, (μ i y : ℂ) * v y) f
section
variable
  {I : Type*}
  [sharedInstance1 : DecidableEq I]
  {X : I → Type*}
  [sharedInstance3 : ∀ i, Fintype (X i)]
  (μ : ∀ i, X i → ℝ)
  (i : I)
include I sharedInstance1 X sharedInstance3 μ i
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_coordinate_average_update
    (f : (∀ j, X j) → ℂ) (x : ∀ j, X j) :
    finiteCoordinateAverage μ i f x = ∑ y, (μ i y : ℂ) * f (Function.update x i y) := by
  exact finite_coordinate_lift_eq_update i _ f x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_coordinate_average_split
    (f : (∀ j, X j) → ℂ) (y : X i) (z : ∀ j : {j : I // j ≠ i}, X j.val) :
    finiteCoordinateAverage μ i f ((Equiv.piSplitAt i X).symm (y, z)) =
      ∑ y', (μ i y' : ℂ) * f ((Equiv.piSplitAt i X).symm (y', z)) := by
  exact finite_coordinate_lift_split i _ f y z
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_coordinate_average_invariant
    (f : (∀ j, X j) → ℂ) (x : ∀ j, X j) (y : X i) :
    finiteCoordinateAverage μ i f (Function.update x i y) = finiteCoordinateAverage μ i f x := by
  simp only [finite_coordinate_average_update, Function.update_idem]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_coordinate_average_add
    (f g : (∀ j, X j) → ℂ) :
    finiteCoordinateAverage μ i (f + g) = finiteCoordinateAverage μ i f + finiteCoordinateAverage μ i g := by
  funext x
  simp only [finite_coordinate_average_update, Pi.add_apply, mul_add, Finset.sum_add_distrib]
end
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_coordinate_average_idempotent {I : Type*} [DecidableEq I]
    {X : I → Type*} [∀ i, Fintype (X i)] (μ : ∀ i, X i → ℝ) (i : I)
    (hmass : ∑ y, μ i y = 1) (f : (∀ j, X j) → ℂ) :
    finiteCoordinateAverage μ i (finiteCoordinateAverage μ i f) = finiteCoordinateAverage μ i f := by
  funext x
  rw [finite_coordinate_average_update]
  simp only [finite_coordinate_average_invariant, ← Finset.sum_mul, ← Complex.ofReal_sum, hmass,
    Complex.ofReal_one, one_mul]
end
end Bounty
end
