import Conjectures.Erdos.P1057.Part077

universe u uA uE uF uG uJ uK uP uX uY v w z

section
open scoped Topology BigOperators Classical
section
open Finset Classical
namespace Bounty
section Scalar
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
  (β : PhysicalPrime P → ℝ) (ρ : ℝ)
  (hP : ∀ g a, a ∈ P g → Nat.Prime a)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootForestScalar : ℂ :=
  (physicalStateMass (fun s : ↥groupsᶜ => V s.val) J ell : ℂ) *
  ∑ Ls : PhysicalMarkLists (fun s : ↥groupsᶜ => P s.val) J ell,
    ∑ Lb : PhysicalMarkLists (fun g => P (e.symm g).val) J ell,
      ((∏ g, ∏ s : PhysicalSlots J ell,
        β ⟨(e.symm g).val, Lb g s⟩ / V (e.symm g).val : ℝ) : ℂ) *
      ∑ code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B),
        (-1 : ℂ) ^ birthForestRank code *
        physicalRootMixedForestAction (n := n) groups e patterns C hC k V q ζ K r θ
          (fun (g : Fin M) (z : P (e.symm g).val) => β ⟨(e.symm g).val, z⟩)
          (fun j => physicalEndpointSchedule q (n + 1) j.val) ρ code
          fullMemoryVacuum Ls (physicalFullMemoryState (fun _ => ∅) Lb
            (fun g => fullEmptyBoundedMemory (UnrestrictedResidueParticle (fun z : P (e.symm g).val => z.val)) B))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_mixed_scalar_forests
    (encode : ((g : Fin M) × P (e.symm g).val) → ℤ) (hinj : Function.Injective encode) :
    physicalRootMixedScalar (n := n) (B := B) groups e patterns C hC V q ζ k K r θ β ρ hP hdis =
      physicalRootForestScalar (n := n) (B := B) groups e patterns C hC V q ζ k K r θ β ρ := by
  unfold physicalRootMixedScalar physicalRootForestScalar
  congr 1
  apply sum_congr rfl
  intro Ls _
  apply sum_congr rfl
  intro Lb _
  congr 1
  apply physical_root_mixed_action_forests _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ encode hinj
  · exact physical_full_state_injective _ _ _
  · exact physical_full_empty_initial_ledger_covers _ _
end Scalar
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Readout
variable {S G : Type*} [Fintype S] [DecidableEq S] [Fintype G] [DecidableEq G]
  {Ps : S → Finset ℕ} [∀ p : PhysicalPrime Ps, NeZero p.2.val]
  {P : G → Finset ℕ} {Z : G → Type*} [∀ g, Fintype (Z g)] {J ell B : ℕ}
  (Vs : S → ℝ) (C : G → Finset (Fin J))
  (μ : ∀ g, P g → ℝ) (ν : ∀ g, Z g → ℝ)
  (empty : ∀ g, BoundedOrderedTuple (Z g) B)
  (boundary : PhysicalBareResidueState Ps J ell →
    ProductBoundedOrderedState (fun g => ↥(P g)) Z (fun _ => J + ell) B → ℂ)
  (F : PhysicalSmallBigState Ps J ell
    (ProductBoundedOrderedState (fun g => ↥(P g)) Z (fun _ => J + ell) B) → ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_readout_of_unnormalized_norm
    (hVs : ∀ s, 0 < Vs s) (hMass : ∀ s, ∑ p ∈ Ps s, 1 / (p : ℝ) = Vs s)
    (hμ : ∀ g p, 0 ≤ μ g p) (hν : ∀ g z, 0 ≤ ν g z)
    (hempty : ∀ g, (empty g).1.val = 0) (hb : ∀ s x, ‖boundary s x‖ ≤ 1)
    {K : ℝ} (hK : 0 ≤ K)
    (hF : cleanActiveNorm (physicalSmallBigMeasure Vs (productMemoryWeight μ ν)) F ≤
      K * cleanActiveNorm (physicalSmallBigMeasure (P := Ps) (J := J) (ell := ell)
        Vs (productMemoryWeight μ ν)) (fun s => fullMemoryVacuum (M := fun _ => J + ell) (B := B) s.2)) :
    ‖physicalSmallBigInitialReadout Vs C μ empty boundary F‖ ≤
      K * ∏ g, (∑ p, μ g p) ^ (J + ell) := by
  apply physical_small_big_initial_readout_operator_bound Vs C μ ν empty boundary F
    hVs hMass hμ hν hempty hb hK
  rw [physical_small_big_normalized_norm_eq, physical_small_big_normalized_norm_eq]
  calc
    _ ≤ Real.sqrt (∏ p : PhysicalPrime Ps, (1 : ℝ) / p.2.val) *
        (K * cleanActiveNorm (physicalSmallBigMeasure Vs (productMemoryWeight μ ν))
          (fun s => fullMemoryVacuum (M := fun _ => J + ell) (B := B) s.2)) :=
      mul_le_mul_of_nonneg_left hF (Real.sqrt_nonneg _)
    _ = _ := by ring
end Readout
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (θ : ℝ)
  (β : (g : Fin M) → P (e.symm g).val → ℝ)
  (retention : Fin (n + 2) → ℝ) (ρ : ℝ)
  (hPs : ∀ (s : ↥groupsᶜ) p, p ∈ P s.val → Nat.Prime p)
  (hPb : ∀ (g : Fin M) p, p ∈ P (e.symm g).val → Nat.Prime p)
  (hdis : ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (e.symm g).val))
variable (code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B))
    (encode : ((g : Fin M) × P (e.symm g).val) → ℤ)
    (ν : (Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))) ×
      Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))))) → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootFourierVectorAction
    (f : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B → ℂ) :
    PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups e → ℂ :=
  finiteOperatorListAction
    (physicalRootFourierRow groups e patterns C hC k V q ζ K θ β retention ρ hPs hPb hdis
      code encode ν)
    ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))
    (fun s => f s.2)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootFourierBoundary
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B) : ℂ :=
  fullMixedCommonBoundaryMultiplier (fun _ : Fin M => J + ell) B
    ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) code ν encode
    (fullMixedCommonInitialPrime x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [∀ z : PhysicalPrime P, NeZero z.2.val] in
theorem physical_root_fourier_boundary_norm_le
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B) :
    ‖physicalRootFourierBoundary groups e code encode ν x‖ ≤ 1 :=
  full_mixed_common_boundary_multiplier_norm_le _ _ _ _ _ _ _
variable [∀ z : PhysicalPrime (fun s : ↥groupsᶜ => P s.val), NeZero z.2.val]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootFourierReadout : ℂ :=
  physicalSmallBigInitialReadout (fun s : ↥groupsᶜ => V s.val) (fun _ : Fin M => ∅)
    (fun g p => β g p / V (e.symm g).val)
    (fun g => fullEmptyBoundedMemory
      (UnrestrictedResidueParticle (fun z : P (e.symm g).val => z.val)) B)
    (fun _ => physicalRootFourierBoundary groups e code encode ν)
    (physicalRootFourierVectorAction groups e patterns C hC k V q ζ K θ β retention ρ
      hPs hPb hdis code encode ν fullMemoryVacuum)
variable [∀ g (z : P (e.symm g).val), NeZero z.val]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_fourier_readout_norm_le
    (hVs : ∀ s : ↥groupsᶜ, 0 < V s.val)
    (hMass : ∀ s : ↥groupsᶜ, ∑ p ∈ P s.val, 1 / (p : ℝ) = V s.val)
    (hμ : ∀ g p, 0 ≤ β g p / V (e.symm g).val)
    {bound : ℝ} (hbound : 0 ≤ bound)
    (hF : cleanActiveNorm
      (physicalSmallBigMeasure (fun s : ↥groupsᶜ => V s.val)
        (productMemoryWeight (fun g p => β g p / V (e.symm g).val)
          (fun g => unrestrictedResidueWeight (fun p => β g p / V (e.symm g).val))))
      (physicalRootFourierVectorAction groups e patterns C hC k V q ζ K θ β retention ρ
        hPs hPb hdis code encode ν fullMemoryVacuum) ≤
      bound * cleanActiveNorm
        (physicalSmallBigMeasure (P := fun s : ↥groupsᶜ => P s.val) (J := J) (ell := ell)
          (fun s : ↥groupsᶜ => V s.val)
          (productMemoryWeight (fun g p => β g p / V (e.symm g).val)
            (fun g => unrestrictedResidueWeight (fun p => β g p / V (e.symm g).val))))
        (fun s : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups e =>
          fullMemoryVacuum s.2)) :
    ‖physicalRootFourierReadout groups e patterns C hC k V q ζ K θ β retention ρ hPs hPb hdis
      code encode ν‖ ≤ bound * ∏ g, (∑ p, β g p / V (e.symm g).val) ^ (J + ell) := by
  apply physical_small_big_readout_of_unnormalized_norm
    (fun s : ↥groupsᶜ => V s.val) (fun _ : Fin M => ∅)
    (fun g p => β g p / V (e.symm g).val)
    (fun g => unrestrictedResidueWeight (fun p => β g p / V (e.symm g).val))
    _ _ _ hVs hMass hμ
  · intro g z
    exact hμ g z.1
  · intro g
    rfl
  · intro s x
    exact physical_root_fourier_boundary_norm_le groups e code encode ν x
  · exact hbound
  · exact hF
end Root
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Support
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
theorem physical_mixed_word_row_edge_invalid (k : K)
    (F : PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B → ℂ)
    (s : PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B)
    (h : ¬ physicalResidueMarksValid s.1.1 s.1.2) :
    physicalMixedWordRow n shared B A Δ D kbig ω μ qghost ρ Vb Vs qedge phase
      (some (.inr k)) F s = 0 := by
  unfold physicalMixedWordRow finiteLocalPhasedRow
  apply sum_eq_zero
  intro e _
  simp only [physicalMixedWordWeight, physicalSmallBigPositiveWeight,
    physicalResidueVertexWeight, if_neg h, zero_mul, mul_zero, ite_self,
    Complex.ofReal_zero]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_word_row_preserves_valid_support (tag : Option (V ⊕ K))
    (F : PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B → ℂ)
    (hF : ∀ s, ¬ physicalResidueMarksValid s.1.1 s.1.2 → F s = 0)
    (s : PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B)
    (h : ¬ physicalResidueMarksValid s.1.1 s.1.2) :
    physicalMixedWordRow n shared B A Δ D kbig ω μ qghost ρ Vb Vs qedge phase
      tag F s = 0 := by
  cases tag with
  | none =>
    unfold physicalMixedWordRow finiteLocalPhasedRow
    apply sum_eq_zero
    intro e _
    rw [hF _ (by
      change ¬ physicalResidueMarksValid s.1.1 (physicalPermuteLabels e.1 s.1.2)
      rwa [physical_residue_marks_valid_permute])]
    exact mul_zero _
  | some tag =>
    cases tag with
    | inl j =>
      unfold physicalMixedWordRow finiteLocalPhasedRow
      apply sum_eq_zero
      intro e _
      rw [hF (physicalMixedWordTarget n shared B A Δ D kbig (some (.inl j)) s e) h]
      exact mul_zero _
    | inr k =>
      exact physical_mixed_word_row_edge_invalid n shared B A Δ D kbig ω μ qghost ρ Vb Vs qedge phase k F s h
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_word_action_invalid
    (tags : List (Option (V ⊕ K)))
    (hedge : ∃ k, some (.inr k) ∈ tags)
    (F : PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B → ℂ)
    (s : PhysicalMixedWordState (Ps := Ps) (J := J) (ell := ell) (M := M) n B)
    (h : ¬ physicalResidueMarksValid s.1.1 s.1.2) :
    finiteOperatorListAction
      (physicalMixedWordRow n shared B A Δ D kbig ω μ qghost ρ Vb Vs qedge phase)
      tags F s = 0 := by
  induction tags generalizing s with
  | nil =>
    rcases hedge with ⟨k, hk⟩
    exact False.elim (List.not_mem_nil hk)
  | cons tag tags ih =>
    rcases hedge with ⟨k, hk⟩
    rcases List.mem_cons.mp hk with heq | hmem
    · subst tag
      exact physical_mixed_word_row_edge_invalid n shared B A Δ D kbig ω μ qghost ρ Vb Vs qedge phase k _ s h
    · exact physical_mixed_word_row_preserves_valid_support n shared B A Δ D kbig ω μ qghost ρ Vb Vs qedge phase tag _
        (fun t ht => ih ⟨k, hmem⟩ t ht) s h
end Support
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
  (β : (g : Fin M) → P (e.symm g).val → ℝ)
  (retention : Fin (n + 2) → ℝ) (ρ : ℝ)
  (hPs : ∀ (s : ↥groupsᶜ) p, p ∈ P s.val → Nat.Prime p)
  (hPb : ∀ (g : Fin M) p, p ∈ P (e.symm g).val → Nat.Prime p)
  (hdis : ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (e.symm g).val))
variable (code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B))
    (encode : ((g : Fin M) × P (e.symm g).val) → ℤ)
    (ν : (Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))) ×
      Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))))) → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_fourier_word_invalid
    (f : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B → ℂ)
    (L : PhysicalMarkLists (fun s : ↥groupsᶜ => P s.val) J ell)
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B)
    (h : ¬ physicalResidueMarksValid (physicalGroupResidueVector r) L) :
    physicalRootFourierWord groups e patterns C hC k V q ζ K r θ β retention ρ
      hPs hPb hdis code encode ν f L x = 0 := by
  unfold physicalRootFourierWord
  apply @physical_mixed_word_action_invalid
    ↥groupsᶜ (Fin M) ↥patterns (Fin (n + 2)) (Fin (n + 1))
    _ _ _ _ (fun a : ↥groupsᶜ => P a.val) (fun g => ↥(P (e.symm g).val))
    _ (fun _ p => p.val)
    (fun g p => inferInstanceAs (NeZero (⟨(e.symm g).val, p⟩ : PhysicalPrime P).2.val))
  · refine ⟨⟨0, Nat.zero_lt_succ n⟩, List.mem_map.mpr ⟨2, ?_, ?_⟩⟩
    · apply List.mem_range.mpr
      omega
    · have hi : 2 < 4 * (n + 1) + 1 := by omega
      simp only [physicalSelectedFineTag, dif_pos hi]
      rfl
  · exact h
end Root
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (pl : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
  (β : (g : Fin M) → P (e.symm g).val → ℝ)
  (retention : Fin (n + 2) → ℝ) (ρ : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootEffectiveFourierAction
    (code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B))
    (encode : ((g : Fin M) × P (e.symm g).val) → ℤ)
    (ν : (Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))) ×
      Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))))) → ℝ)
    (f : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B → ℂ)
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B) : ℂ :=
  let _ : ∀ g (z : P (e.symm g).val), NeZero z.val :=
    fun g z => inferInstanceAs (NeZero (⟨(e.symm g).val, z⟩ : PhysicalPrime P).2.val)
  let Cb := fun key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val)
    (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) =>
      fun g => C key.2.1.val (e.symm g).val
  let kb := fun key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val)
    (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) =>
      k (n - key.1.val) key.2.1.val * (physicalSharedProduct (physicalSharedPrefix key.2.2.1) : ℕ)
  let steps := physicalMixedBigSteps
    ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) pl.1 pl.2
  let sizes := fun g (p : P (e.symm g).val) => p.val
  let shared := fun key g => physicalFullSharedIndices (ell := ell) (Cb key g)
  let aux := fun key (_ : SharedActiveLabels (fun g => ↥(P (e.symm g).val)) (shared key)) =>
    PhysicalAuxLabels (fun g => P (e.symm g).val) (Cb key)
  let delta := fun key => physicalFullEdgeDelta (P := fun g => P (e.symm g).val) (ell := ell) (Cb key) (kb key)
  let displacement := fun key => physicalFullEdgeD (P := fun g => P (e.symm g).val) (ell := ell) (Cb key)
  let omega := fun key (_ : SharedActiveLabels (fun g => ↥(P (e.symm g).val)) (shared key)) (a : PhysicalAuxLabels (fun g => P (e.symm g).val) (Cb key)) =>
    physicalAuxMass (fun g => V (e.symm g).val) (Cb key) a
  let _ := fullPermutationMixedEventFintype (J := Fin (n + 2)) sizes shared B aux delta displacement
  let _ := finiteEventPathFintype (FullPermutationMixedEvent sizes shared B aux delta displacement)
    (fullPermutationMixedEventTarget sizes shared B aux delta displacement) steps x
  fullPermutationMixedPathAction sizes shared B aux delta displacement omega
    (fun g p => β g p / V (e.symm g).val) retention ρ (fun g => V (e.symm g).val) steps
    (fun y path => physicalEffectivePlanSmallFactor (fun (i : patterns) g => C i.val (e.symm g).val)
        (fun (j : Fin (n + 1)) (i : patterns) => k (n - j.val) i.val) B
        (fun s : ↥groupsᶜ => V s.val) (fun _ => q)
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))
        (physicalGroupResidueVector r) pl.1 pl.2 y path *
      finiteEventLocalPhase (FullPermutationMixedEvent sizes shared B aux delta displacement)
        (fullPermutationMixedEventTarget sizes shared B aux delta displacement)
        (physicalRootEffectiveFourierPhase groups e patterns C hC k V ζ K θ β ρ code encode ν)
        steps y path) f x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_plan_fourier_action
    (code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B))
    (encode : ((g : Fin M) × P (e.symm g).val) → ℤ)
    (ν : (Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))) ×
      Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))))) → ℝ)
    (f : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B → ℂ)
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B) :
    physicalRootPlanFourierIntegrand groups e patterns C hC k pl V q ζ K r θ β retention ρ
      code encode ν f x =
    fullMixedCommonBoundaryMultiplier (fun _ : Fin M => J + ell) B
      ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))
      code ν encode (fullMixedCommonInitialPrime x) *
      physicalRootEffectiveFourierAction groups e patterns C hC k pl V q ζ K r θ β retention ρ
        code encode ν f x := by
  unfold physicalRootPlanFourierIntegrand physicalRootEffectiveFourierAction
    fullPermutationMixedPathAction finiteEventPathAction physicalRootEffectiveFourierPhase
  dsimp only
  rw [mul_sum]
  apply sum_congr rfl
  intro path _
  ring
end Root
end Bounty
end
section
open Finset MeasureTheory
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (pl : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
  (β : (g : Fin M) → P (e.symm g).val → ℝ)
  (retention : Fin (n + 2) → ℝ) (ρ : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_plan_fourier_integrable
    (code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B))
    (encode : ((g : Fin M) × P (e.symm g).val) → ℤ)
    (f : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B → ℂ)
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B) :
    Integrable (fun ν => physicalRootPlanFourierIntegrand groups e patterns C hC k pl V q ζ K r θ β retention ρ
      code encode ν f x) (birthFourierCubeMeasure (Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))) ×
      Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))))) := by
  let _ : ∀ g (z : P (e.symm g).val), NeZero z.val :=
    fun g z => inferInstanceAs (NeZero (⟨(e.symm g).val, z⟩ : PhysicalPrime P).2.val)
  let Cb := fun key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val)
    (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) =>
      fun g => C key.2.1.val (e.symm g).val
  let kb := fun key : PhysicalMixedBigKey (Ps := fun s : ↥groupsᶜ => P s.val)
    (J := J) (ell := ell) (I := patterns) (K := Fin (n + 1)) =>
      k (n - key.1.val) key.2.1.val * (physicalSharedProduct (physicalSharedPrefix key.2.2.1) : ℕ)
  let steps := physicalMixedBigSteps
    ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) pl.1 pl.2
  let sizes := fun g (p : P (e.symm g).val) => p.val
  let shared := fun key g => physicalFullSharedIndices (ell := ell) (Cb key g)
  let aux := fun key (_ : SharedActiveLabels (fun g => ↥(P (e.symm g).val)) (shared key)) =>
    PhysicalAuxLabels (fun g => P (e.symm g).val) (Cb key)
  let delta := fun key => physicalFullEdgeDelta (P := fun g => P (e.symm g).val) (ell := ell) (Cb key) (kb key)
  let displacement := fun key => physicalFullEdgeD (P := fun g => P (e.symm g).val) (ell := ell) (Cb key)
  let omega := fun key (_ : SharedActiveLabels (fun g => ↥(P (e.symm g).val)) (shared key)) (a : PhysicalAuxLabels (fun g => P (e.symm g).val) (Cb key)) =>
    physicalAuxMass (fun g => V (e.symm g).val) (Cb key) a
  let _ := fullPermutationMixedEventFintype (J := Fin (n + 2)) sizes shared B aux delta displacement
  let _ := finiteEventPathFintype (FullPermutationMixedEvent sizes shared B aux delta displacement)
    (fullPermutationMixedEventTarget sizes shared B aux delta displacement) steps x
  let F := fun path : FullPermutationMixedPath sizes shared B aux delta displacement steps x =>
    physicalEffectivePlanSmallFactor (fun (i : patterns) g => C i.val (e.symm g).val)
      (fun (j : Fin (n + 1)) (i : patterns) => k (n - j.val) i.val) B
      (fun s : ↥groupsᶜ => V s.val) (fun _ => q)
      ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))
      (physicalGroupResidueVector r) pl.1 pl.2 x path *
    f (finiteEventPathTerminal (FullPermutationMixedEvent sizes shared B aux delta displacement)
      (fullPermutationMixedEventTarget sizes shared B aux delta displacement) steps x path)
  exact physical_selected_plan_fourier_integrable sizes shared B aux delta displacement
    (physicalFullCombinedEdgePhase Cb kb omega β ρ (fun g => V (e.symm g).val) (fun _ => 0)
          (physicalRootKeyCoefficient groups e patterns C hC ζ k K θ)) omega (fun g p => β g p / V (e.symm g).val) retention ρ (fun g => V (e.symm g).val)
    pl.1 pl.2 univ (fun _ => x) (fun path => path) F encode code
end Root
end Bounty
end
section
open Finset MeasureTheory
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
  (β : (g : Fin M) → P (e.symm g).val → ℝ)
  (retention : Fin (n + 2) → ℝ) (ρ : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootMixedFourierIntegrand
    (code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B))
    (encode : ((g : Fin M) × P (e.symm g).val) → ℤ)
    (ν : (Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))) ×
      Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))))) → ℝ)
    (f : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B → ℂ)
    (L : PhysicalMarkLists (fun s : ↥groupsᶜ => P s.val) J ell)
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B) : ℂ :=
  let _ := physicalMixedSmallPlanFintype (Ps := (fun s : ↥groupsᶜ => P s.val))
    (J := J) (ell := ell) (I := patterns) ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))
  ∑ sp : PhysicalMixedSmallPlan (Ps := (fun s : ↥groupsᶜ => P s.val)) (J := J) (ell := ell)
      (I := patterns) ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))),
    physicalRootPlanFourierIntegrand groups e patterns C hC k (L, sp) V q ζ K r θ β retention ρ code encode ν f x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_mixed_forest_fourier
    (code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B))
    (encode : ((g : Fin M) × P (e.symm g).val) → ℤ) (hinj : Function.Injective encode)
    (f : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B → ℂ)
    (L : PhysicalMarkLists (fun s : ↥groupsᶜ => P s.val) J ell)
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B) :
    physicalRootMixedForestAction groups e patterns C hC k V q ζ K r θ β retention ρ code f L x =
      ∫ ν, physicalRootMixedFourierIntegrand groups e patterns C hC k V q ζ K r θ β retention ρ
        code encode ν f L x ∂birthFourierCubeMeasure (Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))) ×
      Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))))) := by
  let _ := physicalMixedSmallPlanFintype (Ps := (fun s : ↥groupsᶜ => P s.val))
    (J := J) (ell := ell) (I := patterns) ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))
  dsimp only [physicalRootMixedForestAction, physicalRootMixedFourierIntegrand]
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro sp _
    exact physical_root_common_forest_fourier groups e patterns C hC k (L, sp) V q ζ K r θ β retention ρ
      code encode hinj f x
  · intro sp _
    exact physical_root_plan_fourier_integrable groups e patterns C hC k (L, sp) V q ζ K r θ β retention ρ
      code encode f x
end Root
end Bounty
end
section
namespace Bounty
section Effective
variable {S K V : Type} [Fintype S] {N J ell : ℕ}
  {Ps : S → Finset ℕ} {P : Fin N → Finset ℕ}
  (hPs : ∀ s p, p ∈ Ps s → Nat.Prime p)
  (hP : ∀ g p, p ∈ P g → Nat.Prime p)
  (hdis : ∀ s g, Disjoint (Ps s) (P g))
  (C : K → Fin N → Finset (Fin J)) (d : K → PhysicalSharedLists Ps J)
  (k : K → ℤ) (B : ℕ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_effective_big_local_phase
    (phase : ∀ (tag : Option (V ⊕ K)), (x : PhysicalFullBoundedState P J ell B) →
      FullPermutationMixedEvent (fun g (p : P g) => p.val)
        (fun key g => physicalFullSharedIndices (ell := ell) (C key g)) B
        (fun key _ => PhysicalAuxLabels P (C key))
        (fun key => physicalFullEdgeDelta (C key) (k key * (physicalSharedProduct (d key) : ℕ)))
        (fun key => physicalFullEdgeD (C key)) tag x → ℂ)
    (steps : List (Option (V ⊕ K)))
    (x : PhysicalFullBoundedState P J ell B)
    (p : FullPermutationMixedPath (fun g (p : P g) => p.val)
      (fun key g => physicalFullSharedIndices (ell := ell) (C key g)) B
      (fun key _ => PhysicalAuxLabels P (C key))
      (fun key => physicalMixedEdgeDelta (C key) (k key) (d key))
      (fun key => physicalMixedEdgeD (C key) (d key)) steps x) :
    finiteEventLocalPhase
      (FullPermutationMixedEvent (fun g (p : P g) => p.val)
        (fun key g => physicalFullSharedIndices (ell := ell) (C key g)) B
        (fun key _ => PhysicalAuxLabels P (C key))
        (fun key => physicalFullEdgeDelta (C key) (k key * (physicalSharedProduct (d key) : ℕ)))
        (fun key => physicalFullEdgeD (C key)))
      (fullPermutationMixedEventTarget (fun g (p : P g) => p.val)
        (fun key g => physicalFullSharedIndices (ell := ell) (C key g)) B
        (fun key _ => PhysicalAuxLabels P (C key))
        (fun key => physicalFullEdgeDelta (C key) (k key * (physicalSharedProduct (d key) : ℕ)))
        (fun key => physicalFullEdgeD (C key)))
      phase steps x (physicalMixedEffectiveBigPathEquiv hPs hP hdis C d k B steps x p) =
    finiteEventLocalPhase
      (FullPermutationMixedEvent (fun g (p : P g) => p.val)
        (fun key g => physicalFullSharedIndices (ell := ell) (C key g)) B
        (fun key _ => PhysicalAuxLabels P (C key))
        (fun key => physicalMixedEdgeDelta (C key) (k key) (d key))
        (fun key => physicalMixedEdgeD (C key) (d key)))
      (fullPermutationMixedEventTarget (fun g (p : P g) => p.val)
        (fun key g => physicalFullSharedIndices (ell := ell) (C key g)) B
        (fun key _ => PhysicalAuxLabels P (C key))
        (fun key => physicalMixedEdgeDelta (C key) (k key) (d key))
        (fun key => physicalMixedEdgeD (C key) (d key)))
      (fun tag x e => phase tag x
        (physicalMixedEffectiveBigEventEquiv hPs hP hdis C d k B tag x e)) steps x p := by
  unfold physicalMixedEffectiveBigPathEquiv physicalMixedEffectiveBigEventEquiv
  exact finite_event_local_phase_equiv _ _ _ _ id _ _ _ _ (fun _ _ _ => rfl) steps x p
end Effective
end Bounty
end
section
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_mixed_effective_local_action
    {S I V K : Type} [Fintype S] {N J ell : ℕ}
    {Ps : S → Finset ℕ} {P : Fin N → Finset ℕ}
    [∀ g, ∀ p : P g, NeZero p.val]
    (hPs : ∀ s p, p ∈ Ps s → Nat.Prime p)
    (hP : ∀ g p, p ∈ P g → Nat.Prime p)
    (hdis : ∀ s g, Disjoint (Ps s) (P g))
    (C : I → Fin N → Finset (Fin J)) (k : K → I → ℤ) (B : ℕ)
    (ω : ∀ i, SharedActiveLabels (fun g => P g)
      (fun g => physicalFullSharedIndices (ell := ell) (C i g)) →
        PhysicalAuxLabels P (C i) → ℝ)
    (μ : ∀ g, P g → ℝ) (q : V → ℝ) (ρ : ℝ) (Vb : Fin N → ℝ)
    (Vs : S → ℝ) (qedge : K → ℝ)
    (ks : List (Option (V ⊕ K))) (r : PhysicalResidues Ps)
    (L : PhysicalMarkLists Ps J ell)
    (pl : PhysicalMixedSmallPlan (Ps := Ps) (J := J) (ell := ell) (I := I) ks) :
    let Cb := fun z : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell)
      (I := I) (K := K) => C z.2.1
    let db := fun z : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell)
      (I := I) (K := K) => physicalSharedPrefix z.2.2.1
    let kb := fun z : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell)
      (I := I) (K := K) => k z.1 z.2.1
    let steps := physicalMixedBigSteps ks L pl
    ∀ (phase : ∀ (tag : Option (V ⊕ PhysicalMixedBigKey (Ps := Ps) (J := J)
          (ell := ell) (I := I) (K := K))),
        (x : PhysicalFullBoundedState P J ell B) →
        FullPermutationMixedEvent (fun g (p : P g) => p.val)
          (fun z g => physicalFullSharedIndices (ell := ell) (Cb z g)) B
          (fun z _ => PhysicalAuxLabels P (Cb z))
          (fun z => physicalFullEdgeDelta (Cb z) (kb z * (physicalSharedProduct (db z) : ℕ)))
          (fun z => physicalFullEdgeD (Cb z)) tag x → ℂ)
      (f : PhysicalFullBoundedState P J ell B → ℂ),
    physicalMixedPlannedBigAction (fun g (p : P g) => p.val)
      (fun i g => physicalFullSharedIndices (ell := ell) (C i g)) B
      (fun i => PhysicalAuxLabels P (C i))
      (fun t i => physicalMixedEdgeDelta (C i) (k t i))
      (fun _ i => physicalMixedEdgeD (C i)) ω μ q ρ Vb ks L pl
      (fun x p =>
        (physicalMixedPlanSmallFactor (fun g (p : P g) => p.val)
          (fun i g => physicalFullSharedIndices (ell := ell) (C i g)) B
          (fun i => PhysicalAuxLabels P (C i))
          (fun t i => physicalMixedEdgeDelta (C i) (k t i))
          (fun _ i => physicalMixedEdgeD (C i))
          (fun t i => physicalMixedBigStep (C i) (k t i)) Vs qedge ks r L pl x p : ℂ) *
        finiteEventLocalPhase
          (FullPermutationMixedEvent (fun g (p : P g) => p.val)
            (fun z g => physicalFullSharedIndices (ell := ell) (Cb z g)) B
            (fun z _ => PhysicalAuxLabels P (Cb z))
            (fun z => physicalMixedEdgeDelta (Cb z) (kb z) (db z))
            (fun z => physicalMixedEdgeD (Cb z) (db z)))
          (fullPermutationMixedEventTarget (fun g (p : P g) => p.val)
            (fun z g => physicalFullSharedIndices (ell := ell) (Cb z g)) B
            (fun z _ => PhysicalAuxLabels P (Cb z))
            (fun z => physicalMixedEdgeDelta (Cb z) (kb z) (db z))
            (fun z => physicalMixedEdgeD (Cb z) (db z)))
          (fun tag x e => phase tag x
            (physicalMixedEffectiveBigEventEquiv hPs hP hdis Cb db kb B tag x e))
          steps x p) f =
    fullPermutationMixedPathAction (fun g (p : P g) => p.val)
      (fun z g => physicalFullSharedIndices (ell := ell) (Cb z g)) B
      (fun z _ => PhysicalAuxLabels P (Cb z))
      (fun z => physicalFullEdgeDelta (Cb z) (kb z * (physicalSharedProduct (db z) : ℕ)))
      (fun z => physicalFullEdgeD (Cb z)) (fun z => ω z.2.1) μ q ρ Vb steps
      (fun x p => physicalEffectivePlanSmallFactor C k B Vs qedge ks r L pl x p *
        finiteEventLocalPhase
          (FullPermutationMixedEvent (fun g (p : P g) => p.val)
            (fun z g => physicalFullSharedIndices (ell := ell) (Cb z g)) B
            (fun z _ => PhysicalAuxLabels P (Cb z))
            (fun z => physicalFullEdgeDelta (Cb z) (kb z * (physicalSharedProduct (db z) : ℕ)))
            (fun z => physicalFullEdgeD (Cb z)))
          (fullPermutationMixedEventTarget (fun g (p : P g) => p.val)
            (fun z g => physicalFullSharedIndices (ell := ell) (Cb z g)) B
            (fun z _ => PhysicalAuxLabels P (Cb z))
            (fun z => physicalFullEdgeDelta (Cb z) (kb z * (physicalSharedProduct (db z) : ℕ)))
            (fun z => physicalFullEdgeD (Cb z)))
          phase steps x p) f := by
  intro Cb db kb steps phase f
  refine (physical_mixed_planned_effective_action hPs hP hdis C k B
    ω μ q ρ Vb ks L pl _ f).trans ?_
  apply congrArg (fun phase' =>
    fullPermutationMixedPathAction (fun g (p : P g) => p.val)
      (fun z g => physicalFullSharedIndices (ell := ell) (Cb z g)) B
      (fun z _ => PhysicalAuxLabels P (Cb z))
      (fun z => physicalFullEdgeDelta (Cb z) (kb z * (physicalSharedProduct (db z) : ℕ)))
      (fun z => physicalFullEdgeD (Cb z)) (fun z => ω z.2.1) μ q ρ Vb steps phase' f)
  funext x p
  rw [physical_mixed_plan_small_factor_effective_pullback C k B hPs hP hdis]
  congr 1
  have h := physical_mixed_effective_big_local_phase hPs hP hdis Cb db kb B
    phase steps x ((physicalMixedEffectiveBigPathEquiv hPs hP hdis Cb db kb B steps x).symm p)
  simpa only [Equiv.apply_symm_apply] using h.symm
end Bounty
end
section
open Finset MeasureTheory
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
  (β : (g : Fin M) → P (e.symm g).val → ℝ)
  (retention : Fin (n + 2) → ℝ) (ρ : ℝ)
  (hPs : ∀ (s : ↥groupsᶜ) p, p ∈ P s.val → Nat.Prime p)
  (hPb : ∀ (g : Fin M) p, p ∈ P (e.symm g).val → Nat.Prime p)
  (hdis : ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (e.symm g).val))
variable (code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B))
    (encode : ((g : Fin M) × P (e.symm g).val) → ℤ)
    (ν : (Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))) ×
      Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))))) → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_fourier_planned_eq_effective
    (pl : PhysicalRootSmallPlan (P := P) (J := J) (ell := ell) (n := n) groups patterns)
    (f : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B → ℂ)
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B) :
    physicalRootFourierPlannedAction groups e patterns C hC k V q ζ K r θ β retention ρ hPs hPb hdis
      code encode ν pl f x =
    physicalRootEffectiveFourierAction groups e patterns C hC k pl V q ζ K r θ β retention ρ
      code encode ν f x := by
  let _ : ∀ g (z : P (e.symm g).val), NeZero z.val :=
    fun g z => inferInstanceAs (NeZero (⟨(e.symm g).val, z⟩ : PhysicalPrime P).2.val)
  have h := physical_mixed_effective_local_action hPs hPb hdis
    (fun (i : patterns) g => C i.val (e.symm g).val)
    (fun (j : Fin (n + 1)) (i : patterns) => k (n - j.val) i.val) B
    (fun (i : patterns) _ a => physicalAuxMass (fun g => V (e.symm g).val)
      (fun g => C i.val (e.symm g).val) a)
    (fun g p => β g p / V (e.symm g).val) retention ρ (fun g => V (e.symm g).val)
    (fun s : ↥groupsᶜ => V s.val) (fun _ => q) ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))
    (physicalGroupResidueVector r) pl.1 pl.2
    (physicalRootEffectiveFourierPhase groups e patterns C hC k V ζ K θ β ρ code encode ν) f
  exact congrFun h x
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_mixed_fourier_word
    (f : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B → ℂ)
    (L : PhysicalMarkLists (fun s : ↥groupsᶜ => P s.val) J ell)
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B) :
    physicalRootMixedFourierIntegrand groups e patterns C hC k V q ζ K r θ β retention ρ
      code encode ν f L x =
    fullMixedCommonBoundaryMultiplier (fun _ : Fin M => J + ell) B
      ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) code ν encode (fullMixedCommonInitialPrime x) *
      physicalRootFourierWord groups e patterns C hC k V q ζ K r θ β retention ρ hPs hPb hdis
        code encode ν f L x := by
  let _ := physicalMixedSmallPlanFintype (Ps := (fun s : ↥groupsᶜ => P s.val))
    (J := J) (ell := ell) (I := patterns) ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))
  unfold physicalRootMixedFourierIntegrand
  rw [physical_root_fourier_word_eq_plans, mul_sum]
  apply sum_congr rfl
  intro sp _
  rw [physical_root_plan_fourier_action, physical_root_fourier_planned_eq_effective]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_forest_eq_integral_word
    (hinj : Function.Injective encode)
    (f : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B → ℂ)
    (L : PhysicalMarkLists (fun s : ↥groupsᶜ => P s.val) J ell)
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B) :
    physicalRootMixedForestAction groups e patterns C hC k V q ζ K r θ β retention ρ code f L x =
      ∫ ν, fullMixedCommonBoundaryMultiplier (fun _ : Fin M => J + ell) B
      ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) code ν encode (fullMixedCommonInitialPrime x) *
        physicalRootFourierWord groups e patterns C hC k V q ζ K r θ β retention ρ hPs hPb hdis
          code encode ν f L x ∂birthFourierCubeMeasure (Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))) ×
      Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))))) := by
  rw [physical_root_mixed_forest_fourier groups e patterns C hC k V q ζ K r θ β retention ρ
    code encode hinj f L x]
  apply MeasureTheory.integral_congr_ae
  filter_upwards [] with ν
  exact physical_root_mixed_fourier_word groups e patterns C hC k V q ζ K r θ β retention ρ
    hPs hPb hdis code encode ν f L x
end Root
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (θ : ℝ)
  (β : (g : Fin M) → P (e.symm g).val → ℝ)
  (retention : Fin (n + 2) → ℝ) (ρ : ℝ)
  (hPs : ∀ (s : ↥groupsᶜ) p, p ∈ P s.val → Nat.Prime p)
  (hPb : ∀ (g : Fin M) p, p ∈ P (e.symm g).val → Nat.Prime p)
  (hdis : ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (e.symm g).val))
variable (code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B))
    (encode : ((g : Fin M) × P (e.symm g).val) → ℤ)
    (ν : (Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))) ×
      Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))))) → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_fourier_vector_invalid
    (f : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B → ℂ)
    (r : PhysicalResidues (fun s : ↥groupsᶜ => P s.val))
    (L : PhysicalMarkLists (fun s : ↥groupsᶜ => P s.val) J ell)
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B)
    (h : ¬ physicalResidueMarksValid r L) :
    physicalRootFourierVectorAction groups e patterns C hC k V q ζ K θ β retention ρ
      hPs hPb hdis code encode ν f ((r, L), x) = 0 := by
  have hv : physicalGroupResidueVector ((physicalGroupResidueVectorEquiv P groupsᶜ).symm r) = r :=
      (physicalGroupResidueVectorEquiv P groupsᶜ).apply_symm_apply r
  have hz := physical_root_fourier_word_invalid groups e patterns C hC k V q ζ K
    ((physicalGroupResidueVectorEquiv P groupsᶜ).symm r) θ β retention ρ
    hPs hPb hdis code encode ν f L x (by simpa only [hv] using h)
  rw [physical_root_fourier_word_rows, hv] at hz
  exact hz
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hPs hPb hdis in
theorem physical_root_mixed_forest_invalid
    (hinj : Function.Injective encode)
    (f : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B → ℂ)
    (r : PhysicalGroupResidues P groupsᶜ)
    (L : PhysicalMarkLists (fun s : ↥groupsᶜ => P s.val) J ell)
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B)
    (h : ¬ physicalResidueMarksValid (physicalGroupResidueVector r) L) :
    physicalRootMixedForestAction groups e patterns C hC k V q ζ K r θ β retention ρ
      code f L x = 0 := by
  rw [physical_root_forest_eq_integral_word groups e patterns C hC k V q ζ K r θ β retention ρ
    hPs hPb hdis code encode hinj f L x]
  simp only [physical_root_fourier_word_invalid groups e patterns C hC k V q ζ K r θ β retention ρ
    hPs hPb hdis code encode _ f L x h, mul_zero, MeasureTheory.integral_zero]
end Root
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Scalar
variable {N M J ell B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (V : Fin N → ℝ) (β : (g : Fin M) → P (e.symm g).val → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootInitialScalar
    (F : PhysicalGroupResidues P groupsᶜ →
      PhysicalMarkLists (fun s : ↥groupsᶜ => P s.val) J ell →
      PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B → ℂ) : ℂ :=
  ∑ r : PhysicalGroupResidues P groupsᶜ,
    ((∏ a : ↥(physicalPrimeGroups P groupsᶜ), 1 / (a.val.2.val : ℝ) : ℝ) : ℂ) *
      ((physicalStateMass (fun s : ↥groupsᶜ => V s.val) J ell : ℂ) *
        ∑ Ls : PhysicalMarkLists (fun s : ↥groupsᶜ => P s.val) J ell,
          ∑ Lb : PhysicalMarkLists (fun g => P (e.symm g).val) J ell,
            ((∏ g, ∏ i : PhysicalSlots J ell, β g (Lb g i) / V (e.symm g).val : ℝ) : ℂ) *
              F r Ls (physicalFullMemoryState (fun _ : Fin M => ∅) Lb
                (fun g => fullEmptyBoundedMemory
                  (UnrestrictedResidueParticle (fun z : P (e.symm g).val => z.val)) B)))
variable [∀ z : PhysicalPrime (fun s : ↥groupsᶜ => P s.val), NeZero z.2.val]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_initial_scalar_eq_readout
    (boundary : PhysicalBareResidueState (fun s : ↥groupsᶜ => P s.val) J ell →
      PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B → ℂ)
    (F : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups e → ℂ)
    (hF : ∀ r L x, ¬ physicalResidueMarksValid r L → F ((r, L), x) = 0) :
    physicalRootInitialScalar groups e V β
      (fun r L x => boundary (physicalGroupResidueVector r, L) x *
        F ((physicalGroupResidueVector r, L), x)) =
      physicalSmallBigInitialReadout (fun s : ↥groupsᶜ => V s.val) (fun _ : Fin M => ∅)
        (fun g p => β g p / V (e.symm g).val)
        (fun g => fullEmptyBoundedMemory
          (UnrestrictedResidueParticle (fun z : P (e.symm g).val => z.val)) B)
        boundary F := by
  let ψ : PhysicalResidues (fun s : ↥groupsᶜ => P s.val) → ℂ := fun r =>
    (physicalStateMass (fun s : ↥groupsᶜ => V s.val) J ell : ℂ) *
      ∑ Ls : PhysicalMarkLists (fun s : ↥groupsᶜ => P s.val) J ell,
        ∑ Lb : PhysicalMarkLists (fun g => P (e.symm g).val) J ell,
          ((∏ g, ∏ i : PhysicalSlots J ell, β g (Lb g i) / V (e.symm g).val : ℝ) : ℂ) *
            (boundary (r, Ls) (physicalFullMemoryState (fun _ : Fin M => ∅) Lb
              (fun g => fullEmptyBoundedMemory
                (UnrestrictedResidueParticle (fun z : P (e.symm g).val => z.val)) B)) *
              F ((r, Ls), physicalFullMemoryState (fun _ : Fin M => ∅) Lb
                (fun g => fullEmptyBoundedMemory
                  (UnrestrictedResidueParticle (fun z : P (e.symm g).val => z.val)) B)))
  calc
    _ = ∑ r : PhysicalResidues (fun s : ↥groupsᶜ => P s.val),
        ((∏ p : PhysicalPrime (fun s : ↥groupsᶜ => P s.val),
          1 / (p.2.val : ℝ) : ℝ) : ℂ) * ψ r :=
      physical_group_residue_weighted_sum P groupsᶜ ψ
    _ = _ := by
      rw [physical_small_big_initial_readout_eq_raw _ _ _ _ _ _ hF]
      dsimp only [ψ]
      conv_rhs => rw [mul_sum]
      apply sum_congr rfl
      intro r _
      exact mul_left_comm _ _ _
end Scalar
end Bounty
end
section
open Finset MeasureTheory
open scoped Classical
namespace Bounty
section Scalar
variable {N M J ell B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (V : Fin N → ℝ) (β : (g : Fin M) → P (e.symm g).val → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_initial_scalar_integral
    {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    (F : Ω → PhysicalGroupResidues P groupsᶜ →
      PhysicalMarkLists (fun s : ↥groupsᶜ => P s.val) J ell →
      PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B → ℂ)
    (hF : ∀ r L x, Integrable (fun ω => F ω r L x) μ) :
    (∫ ω, physicalRootInitialScalar groups e V β (F ω) ∂μ) =
      physicalRootInitialScalar groups e V β (fun r L x => ∫ ω, F ω r L x ∂μ) := by
  unfold physicalRootInitialScalar
  rw [integral_finsetSum]
  · apply sum_congr rfl
    intro r _
    rw [integral_const_mul, integral_const_mul, integral_finsetSum]
    · congr 2
      apply sum_congr rfl
      intro Ls _
      rw [integral_finsetSum]
      · apply sum_congr rfl
        intro Lb _
        exact integral_const_mul _ _
      · intro Lb _
        exact (hF r Ls _).const_mul _
    · intro Ls _
      exact integrable_finsetSum _ (fun Lb _ => (hF r Ls _).const_mul _)
  · intro r _
    exact (integrable_finsetSum _ (fun Ls _ =>
      integrable_finsetSum _ (fun Lb _ => (hF r Ls _).const_mul _))).const_mul _ |>.const_mul _
end Scalar
end Bounty
end
section
open Finset MeasureTheory
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
  (β : (g : Fin M) → P (e.symm g).val → ℝ)
  (retention : Fin (n + 2) → ℝ) (ρ : ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_mixed_fourier_integrable
    (code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B))
    (encode : ((g : Fin M) × P (e.symm g).val) → ℤ)
    (f : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B → ℂ)
    (L : PhysicalMarkLists (fun s : ↥groupsᶜ => P s.val) J ell)
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B) :
    Integrable (fun ν => physicalRootMixedFourierIntegrand groups e patterns C hC k V q ζ K r θ β retention ρ
      code encode ν f L x) (birthFourierCubeMeasure (Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))) ×
      Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))))) := by
  let _ := physicalMixedSmallPlanFintype (Ps := (fun s : ↥groupsᶜ => P s.val))
    (J := J) (ell := ell) (I := patterns) ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))
  unfold physicalRootMixedFourierIntegrand
  apply integrable_finsetSum
  intro sp _
  exact physical_root_plan_fourier_integrable groups e patterns C hC k (L, sp) V q ζ K r θ β retention ρ
    code encode f x
end Root
end Bounty
end
section
open Finset MeasureTheory
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
  (β : (g : Fin M) → P (e.symm g).val → ℝ)
  (retention : Fin (n + 2) → ℝ) (ρ : ℝ)
  (hPs : ∀ (s : ↥groupsᶜ) p, p ∈ P s.val → Nat.Prime p)
  (hPb : ∀ (g : Fin M) p, p ∈ P (e.symm g).val → Nat.Prime p)
  (hdis : ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (e.symm g).val))
variable (code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B))
    (encode : ((g : Fin M) × P (e.symm g).val) → ℤ)
    (ν : (Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))) ×
      Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))))) → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_fourier_word_integrable
    (f : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B → ℂ)
    (L : PhysicalMarkLists (fun s : ↥groupsᶜ => P s.val) J ell)
    (x : PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B) :
    Integrable (fun ν => fullMixedCommonBoundaryMultiplier (fun _ : Fin M => J + ell) B
      ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))) code ν encode
      (fullMixedCommonInitialPrime x) *
      physicalRootFourierWord groups e patterns C hC k V q ζ K r θ β retention ρ hPs hPb hdis
        code encode ν f L x) (birthFourierCubeMeasure (Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))) ×
      Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))))) := by
  have h := physical_root_mixed_fourier_integrable groups e patterns C hC k V q ζ K r θ β retention ρ
    code encode f L x
  exact h.congr (Filter.Eventually.of_forall fun ν =>
    physical_root_mixed_fourier_word groups e patterns C hC k V q ζ K r θ β retention ρ
      hPs hPb hdis code encode ν f L x)
end Root
end Bounty
end
section
open Finset MeasureTheory
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (θ : ℝ)
  (β : (g : Fin M) → P (e.symm g).val → ℝ)
  (retention : Fin (n + 2) → ℝ) (ρ : ℝ)
  (hPs : ∀ (s : ↥groupsᶜ) p, p ∈ P s.val → Nat.Prime p)
  (hPb : ∀ (g : Fin M) p, p ∈ P (e.symm g).val → Nat.Prime p)
  (hdis : ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (e.symm g).val))
variable (code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B))
    (encode : ((g : Fin M) × P (e.symm g).val) → ℤ)
    (ν : (Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))) ×
      Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))))) → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootForestContribution : ℂ :=
  physicalRootInitialScalar groups e V β
    (fun r L x => physicalRootMixedForestAction groups e patterns C hC k V q ζ K r θ β retention ρ
      code fullMemoryVacuum L x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalRootFourierContribution : ℂ :=
  physicalRootInitialScalar groups e V β
    (fun r L x => physicalRootFourierBoundary groups e code encode ν x *
      physicalRootFourierWord groups e patterns C hC k V q ζ K r θ β retention ρ hPs hPb hdis
        code encode ν fullMemoryVacuum L x)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_forest_contribution_integral
    (hinj : Function.Injective encode) :
    physicalRootForestContribution groups e patterns C hC k V q ζ K θ β retention ρ code =
      ∫ ν, physicalRootFourierContribution groups e patterns C hC k V q ζ K θ β retention ρ
        hPs hPb hdis code encode ν ∂birthFourierCubeMeasure
          (Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
            ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))) ×
          Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
            ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))))) := by
  unfold physicalRootForestContribution physicalRootFourierContribution
  rw [physical_root_initial_scalar_integral]
  · congr 1
    funext r L x
    exact physical_root_forest_eq_integral_word groups e patterns C hC k V q ζ K r θ β retention ρ
      hPs hPb hdis code encode hinj fullMemoryVacuum L x
  · intro r L x
    exact physical_root_fourier_word_integrable groups e patterns C hC k V q ζ K r θ β retention ρ
      hPs hPb hdis code encode fullMemoryVacuum L x
variable [∀ z : PhysicalPrime (fun s : ↥groupsᶜ => P s.val), NeZero z.2.val]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_fourier_contribution_eq_readout :
    physicalRootFourierContribution groups e patterns C hC k V q ζ K θ β retention ρ
      hPs hPb hdis code encode ν =
      physicalRootFourierReadout groups e patterns C hC k V q ζ K θ β retention ρ
        hPs hPb hdis code encode ν := by
  exact physical_root_initial_scalar_eq_readout groups e V β
    (fun _ => physicalRootFourierBoundary groups e code encode ν)
    (physicalRootFourierVectorAction groups e patterns C hC k V q ζ K θ β retention ρ
      hPs hPb hdis code encode ν fullMemoryVacuum)
      (physical_root_fourier_vector_invalid groups e patterns C hC k V q ζ K θ β retention ρ
        hPs hPb hdis code encode ν fullMemoryVacuum)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_forest_contribution_norm_le
    (hinj : Function.Injective encode)
    {bound : ℝ} (hbound : ∀ ν,
      ‖physicalRootFourierReadout groups e patterns C hC k V q ζ K θ β retention ρ
        hPs hPb hdis code encode ν‖ ≤ bound) :
    ‖physicalRootForestContribution groups e patterns C hC k V q ζ K θ β retention ρ code‖ ≤ bound := by
  let _ : IsProbabilityMeasure (birthFourierCubeMeasure
    (Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
      ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))) ×
    Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
      ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))))) :=
    birthFourierCubeMeasure_probability _
  rw [physical_root_forest_contribution_integral groups e patterns C hC k V q ζ K θ β retention ρ
    hPs hPb hdis code encode hinj]
  simpa using norm_integral_le_of_norm_le_const
    (μ := birthFourierCubeMeasure
      (Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))) ×
      Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))))))
    (Filter.Eventually.of_forall fun ν =>
    (congrArg norm (physical_root_fourier_contribution_eq_readout groups e patterns C hC k V q ζ K
      θ β retention ρ hPs hPb hdis code encode ν)).trans_le (hbound ν))
end Root
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Scalar
variable {N M J ell B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (V : Fin N → ℝ) (β : (g : Fin M) → P (e.symm g).val → ℝ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_initial_scalar_add
    (F G : PhysicalGroupResidues P groupsᶜ →
      PhysicalMarkLists (fun s : ↥groupsᶜ => P s.val) J ell →
      PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B → ℂ) :
    physicalRootInitialScalar groups e V β (fun r L x => F r L x + G r L x) =
      physicalRootInitialScalar groups e V β F + physicalRootInitialScalar groups e V β G := by
  simp only [physicalRootInitialScalar, mul_add, sum_add_distrib]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_initial_scalar_const_mul (c : ℂ)
    (F : PhysicalGroupResidues P groupsᶜ →
      PhysicalMarkLists (fun s : ↥groupsᶜ => P s.val) J ell →
      PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B → ℂ) :
    physicalRootInitialScalar groups e V β (fun r L x => c * F r L x) =
      c * physicalRootInitialScalar groups e V β F := by
  have hm (a b : ℂ) : a * (c * b) = c * (a * b) := mul_left_comm a c b
  simp only [physicalRootInitialScalar, hm, ← mul_sum]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_initial_scalar_finset_sum
    {T : Type*} (s : Finset T)
    (F : T → PhysicalGroupResidues P groupsᶜ →
      PhysicalMarkLists (fun s : ↥groupsᶜ => P s.val) J ell →
      PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B → ℂ) :
    physicalRootInitialScalar groups e V β (fun r L x => ∑ t ∈ s, F t r L x) =
      ∑ t ∈ s, physicalRootInitialScalar groups e V β (F t) := by
  induction s using Finset.induction_on with
  | empty => simp only [sum_empty, physicalRootInitialScalar, mul_zero, sum_const_zero]
  | @insert t s ht ih =>
    simp only [sum_insert ht]
    rw [physical_root_initial_scalar_add, ih]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_initial_scalar_weighted_sum
    {T : Type*} [Fintype T] (a : T → ℂ)
    (F : T → PhysicalGroupResidues P groupsᶜ →
      PhysicalMarkLists (fun s : ↥groupsᶜ => P s.val) J ell →
      PhysicalFullBoundedState (fun g => P (e.symm g).val) J ell B → ℂ) :
    physicalRootInitialScalar groups e V β (fun r L x => ∑ t, a t * F t r L x) =
      ∑ t, a t * physicalRootInitialScalar groups e V β (F t) := by
  rw [physical_root_initial_scalar_finset_sum]
  apply sum_congr rfl
  intro t _
  exact physical_root_initial_scalar_const_mul groups e V β (a t) (F t)
end Scalar
end Bounty
end
section
open Finset Classical
namespace Bounty
section Scalar
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (θ : ℝ)
  (β : PhysicalPrime P → ℝ) (ρ : ℝ)
  (hP : ∀ g a, a ∈ P g → Nat.Prime a)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_original_scalar_forest_sum
    (encode : ((g : Fin M) × P (e.symm g).val) → ℤ) (hinj : Function.Injective encode) :
    (∑ r : PhysicalGroupResidues P groupsᶜ,
      ((∏ a : ↥(physicalPrimeGroups P groupsᶜ), 1 / (a.val.2.val : ℝ) : ℝ) : ℂ) *
        physicalRootMixedScalar (n := n) (B := B)
          groups e patterns C hC V q ζ k K r θ β ρ hP hdis) =
      ∑ code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B),
        (-1 : ℂ) ^ birthForestRank code *
          physicalRootForestContribution groups e patterns C hC k V q ζ K θ
            (fun (g : Fin M) (z : P (e.symm g).val) => β ⟨(e.symm g).val, z⟩)
            (fun j => physicalEndpointSchedule q (n + 1) j.val) ρ code := by
  calc
    _ = ∑ r : PhysicalGroupResidues P groupsᶜ,
        ((∏ a : ↥(physicalPrimeGroups P groupsᶜ), 1 / (a.val.2.val : ℝ) : ℝ) : ℂ) *
          physicalRootForestScalar (n := n) (B := B)
            groups e patterns C hC V q ζ k K r θ β ρ := by
      apply sum_congr rfl
      intro r _
      rw [physical_root_mixed_scalar_forests groups e patterns C hC V q ζ k K r θ β ρ hP hdis encode hinj]
    _ = _ := by
      exact physical_root_initial_scalar_weighted_sum groups e V
        (fun (g : Fin M) (z : P (e.symm g).val) => β ⟨(e.symm g).val, z⟩)
        (fun code => (-1 : ℂ) ^ birthForestRank code)
        (fun code r L x => physicalRootMixedForestAction groups e patterns C hC k V q ζ K r θ
          (fun (g : Fin M) (z : P (e.symm g).val) => β ⟨(e.symm g).val, z⟩)
          (fun j => physicalEndpointSchedule q (n + 1) j.val) ρ code fullMemoryVacuum L x)
end Scalar
end Bounty
end
section
open Finset Filter
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_physical_root_scalar_two_regime
    {a c budget E G Cv Ca dimension Ch : ℝ}
    (ha : 0 < a) (hc : 0 < c) (hbudget : 0 ≤ budget) (hE : 0 ≤ E)
    (hdimension : 0 ≤ dimension) (hD : 0 ≤ G + Ca + dimension)
    (hgain : E + Cv + 2 ≤ G) :
    ∀ᶠ L : ℝ in atTop,
    ∀ (I : Type) (N M J ell n B : ℕ) (P : Fin N → Finset ℕ)
      [∀ z : PhysicalPrime P, NeZero z.2.val]
      (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
      (V : Fin N → ℝ) (patterns : Finset I)
      (cuts : I → Fin N → Finset (Fin J))
      (hcuts : ∀ i : patterns, ∀ g : ↥groupsᶜ, cuts i.val g.val = ∅)
      (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
      (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
        PhysicalAuxLabels P (cuts i) → ℂ)
      (θ : ℝ) (beta : PhysicalPrime P → ℝ) (ρ : ℝ)
      (hP : ∀ g p, p ∈ P g → Nat.Prime p)
      (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
      (encode : ((g : Fin M) × P (e.symm g).val) → ℤ)
      (_hinj : Function.Injective encode),
      let m := Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))
      let F : BirthForestCode m → ℂ := fun code =>
        physicalRootForestContribution groups e patterns cuts hcuts k V q ζ K θ
          (fun (g : Fin M) (p : P (e.symm g).val) => beta ⟨(e.symm g).val, p⟩)
          (fun j => physicalEndpointSchedule q (n + 1) j.val) ρ code
      L ^ a ≤ ((n + 1 : ℕ) : ℝ) →
      ∀ b H A ε : ℝ, L ^ c ≤ b → (m : ℝ) ≤ L ^ dimension →
        0 ≤ H → H ≤ L ^ Ch → 0 ≤ A → A ≤ L ^ (budget * (((n + 1 : ℕ) : ℝ) + 1)) →
        0 ≤ ε → (m : ℝ) ^ 2 * ε ≤ Real.exp (-b) →
        let cutoff := Nat.ceil (((2 * budget + (E + 1) + 1) * ((n + 1 : ℕ) : ℝ) * Real.log L) / b)
        (∀ code, birthForestRank code < cutoff →
          ‖F code‖ ≤ H * L ^ ((-G + Cv) * ((n + 1 : ℕ) : ℝ) + Cv +
            2 * birthForestRank code * (G + Ca))) →
        (∀ code, cutoff ≤ birthForestRank code → ‖F code‖ ≤ A * ε ^ birthForestRank code) →
        ‖∑ r : PhysicalGroupResidues P groupsᶜ,
          ((∏ p : ↥(physicalPrimeGroups P groupsᶜ), 1 / (p.val.2.val : ℝ) : ℝ) : ℂ) *
            physicalRootMixedScalar (n := n) (B := B)
              groups e patterns cuts hcuts V q ζ k K r θ beta ρ hP hdis‖ ≤
          L ^ (-(E * ((n + 1 : ℕ) : ℝ))) := by
  filter_upwards [eventually_birthForest_two_regime_power_saving
    ha hc hbudget hE hdimension hD hgain] with L hL
  intro I N M J ell n B P inst groups e V patterns cuts hcuts q ζ k K θ beta ρ hP hdis encode hinj
    m F hN b H A ε hb hm hH hHb hA hAb hε hεb cutoff hlow hhigh
  have hbound := hL (n + 1) m hN b H A ε hb hm hH hHb hA hAb hε hεb F hlow hhigh
  rw [physical_root_original_scalar_forest_sum groups e patterns cuts hcuts V q ζ k K θ beta ρ
    hP hdis encode hinj]
  exact hbound
end Bounty
end
section
open Finset MeasureTheory
open scoped Classical
namespace Bounty
section Scalar
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (β : PhysicalPrime P → ℝ) (ρ : ℝ)
  (hP : ∀ g a, a ∈ P g → Nat.Prime a)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_normalized_mixed_scalar_integral
    (a c : ℝ)
    (hint : ∀ r : PhysicalGroupResidues P groupsᶜ,
      IntervalIntegrable (fun θ => physicalRootMixedScalar
        (P := P) (J := J) (ell := ell) (n := n) (B := B)
        groups e patterns C hC V q ζ k K r θ β ρ hP hdis) volume a c) :
    (∫ θ in a..c, physicalRootNormalizedMixedScalar
        (P := P) (J := J) (ell := ell) (n := n) (B := B)
        groups e patterns C hC V q ζ k K θ β ρ hP hdis) =
      ∑ r : PhysicalGroupResidues P groupsᶜ,
        ((∏ p : ↥(physicalPrimeGroups P groupsᶜ), 1 / (p.val.2.val : ℝ) : ℝ) : ℂ) *
          ∫ θ in a..c, physicalRootMixedScalar
            (P := P) (J := J) (ell := ell) (n := n) (B := B)
            groups e patterns C hC V q ζ k K r θ β ρ hP hdis := by
  unfold physicalRootNormalizedMixedScalar
  rw [intervalIntegral.integral_finsetSum (fun r _ => (hint r).const_mul _)]
  apply Finset.sum_congr rfl
  intro r _
  exact intervalIntegral.integral_const_mul _ _
end Scalar
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Scalar
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
  (β : PhysicalPrime P → ℝ) (ρ ρ' : ℝ)
  (hP : ∀ g a, a ∈ P g → Nat.Prime a)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_mixed_scalar_rho_eq
    (hk : ∀ t < n + 1, ∀ i ∈ patterns, ∀ g a, a ∈ P g → ¬ (a : ℤ) ∣ k t i)
    (hV : ∀ g, V g ≠ 0) (hρ : ρ ≠ 0) (hρ' : ρ' ≠ 0)
    (hB : (physicalPrimeGroups P groups).card ≤ B) (hq : 0 ≤ q) :
    physicalRootMixedScalar (n := n) (B := B)
        groups e patterns C hC V q ζ k K r θ β ρ hP hdis =
      physicalRootMixedScalar (n := n) (B := B)
        groups e patterns C hC V q ζ k K r θ β ρ' hP hdis := by
  exact (physical_root_small_plan_eq_mixed_scalar (n := n) (B := B)
    groups e patterns C hC V q ζ k K r θ β ρ hP hdis hk hV hρ hB hq).symm.trans
    (physical_root_small_plan_eq_mixed_scalar (n := n) (B := B)
      groups e patterns C hC V q ζ k K r θ β ρ' hP hdis hk hV hρ' hB hq)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_normalized_mixed_scalar_rho_eq
    (hk : ∀ t < n + 1, ∀ i ∈ patterns, ∀ g a, a ∈ P g → ¬ (a : ℤ) ∣ k t i)
    (hV : ∀ g, V g ≠ 0) (hρ : ρ ≠ 0) (hρ' : ρ' ≠ 0)
    (hB : (physicalPrimeGroups P groups).card ≤ B) (hq : 0 ≤ q) :
    physicalRootNormalizedMixedScalar (n := n) (B := B)
        groups e patterns C hC V q ζ k K θ β ρ hP hdis =
      physicalRootNormalizedMixedScalar (n := n) (B := B)
        groups e patterns C hC V q ζ k K θ β ρ' hP hdis := by
  unfold physicalRootNormalizedMixedScalar
  apply sum_congr rfl
  intro r _
  exact congrArg (fun z : ℂ =>
    ((∏ a : ↥(physicalPrimeGroups P groupsᶜ), 1 / (a.val.2.val : ℝ) : ℝ) : ℂ) * z)
    (physical_root_mixed_scalar_rho_eq groups e patterns C hC V q ζ k K r θ β ρ ρ'
      hP hdis hk hV hρ hρ' hB hq)
end Scalar
end Bounty
end
section
open Finset MeasureTheory
open scoped Classical
namespace Bounty
section SmallPlan
variable {I : Type} {N J ell n : ℕ} {P : Fin N → Finset ℕ}
  [∀ a : PhysicalPrime P, NeZero a.2.val]
  (groups : Finset (Fin N)) (patterns : Finset I)
  (C : I → Fin N → Finset (Fin J))
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (β : PhysicalPrime P → ℝ) (B : ℕ) (r : PhysicalGroupResidues P groupsᶜ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_mixed_path_integrand_theta_continuous
    (L : PhysicalMarkLists P J ell)
    (p : Fin (n + 1) → PhysicalEdgeLabels P J ell patterns C × PhysicalMarkLists P J ell) :
    Continuous (fun θ : ℝ =>
      physicalRootMixedPathIntegrand groups patterns C V q ζ k K β B r θ L p) := by
  unfold physicalRootMixedPathIntegrand
  exact ((continuous_const.mul
    (physical_memory_fourier_walk_scalar_continuous V patterns C ζ k K
      (finitePathLabels p) (finitePathMarks L p) (n + 1))).mul continuous_const).mul continuous_const
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_small_plan_sum_theta_continuous
    (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅) :
    Continuous (fun θ : ℝ =>
      physicalRootSmallPlanSum (n := n) groups patterns C hC V q ζ k K β B r θ) := by
  unfold physicalRootSmallPlanSum physicalRootSmallPlanSumCore
  apply continuous_finsetSum
  intro x _
  exact physical_root_mixed_path_integrand_theta_continuous
    groups patterns C V q ζ k K β B r _ _
end SmallPlan
section Scalar
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ a : PhysicalPrime P, NeZero a.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (β : PhysicalPrime P → ℝ) (ρ : ℝ)
  (hP : ∀ g a, a ∈ P g → Nat.Prime a)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
  (hk : ∀ t < n + 1, ∀ i ∈ patterns, ∀ g a, a ∈ P g → ¬ (a : ℤ) ∣ k t i)
  (hV : ∀ g, V g ≠ 0) (hρ : ρ ≠ 0)
  (hB : (physicalPrimeGroups P groups).card ≤ B) (hq : 0 ≤ q)
include hk hV hρ hB hq
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_mixed_scalar_theta_continuous
    (r : PhysicalGroupResidues P groupsᶜ) :
    Continuous (fun θ : ℝ => physicalRootMixedScalar (n := n) (B := B)
      groups e patterns C hC V q ζ k K r θ β ρ hP hdis) := by
  apply (physical_root_small_plan_sum_theta_continuous
    groups patterns C V q ζ k K β B r hC).congr
  intro θ
  exact physical_root_small_plan_eq_mixed_scalar
    groups e patterns C hC V q ζ k K r θ β ρ hP hdis hk hV hρ hB hq
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_mixed_scalar_theta_intervalIntegrable
    (r : PhysicalGroupResidues P groupsᶜ) (a b : ℝ) :
    IntervalIntegrable (fun θ : ℝ => physicalRootMixedScalar (n := n) (B := B)
      groups e patterns C hC V q ζ k K r θ β ρ hP hdis) volume a b :=
  (physical_root_mixed_scalar_theta_continuous
    groups e patterns C hC V q ζ k K β ρ hP hdis hk hV hρ hB hq r).intervalIntegrable a b
end Scalar
end Bounty
end
section
open Finset MeasureTheory
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_residue_model_normalized_mixed_integral
    {I : Type} {N M J ell n : ℕ} {P : Fin N → Finset ℕ}
    [∀ a : PhysicalPrime P, NeZero a.2.val]
    (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
    (V : Fin N → ℝ) (patterns : Finset I)
    (C : I → Fin N → Finset (Fin J))
    (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
    (q : ℝ) (hq : 0 ≤ q) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
    (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
      PhysicalAuxLabels P (C i) → ℂ)
    (hV : ∀ g, 0 < V g) (hP : ∀ g a, a ∈ P g → Nat.Prime a)
    (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
    (hk : ∀ t < n + 1, ∀ i ∈ patterns, ∀ g a, a ∈ P g → ¬ (a : ℤ) ∣ k t i)
    (baseline : PhysicalPrime P → ℝ)
    (hb : ∀ a : PhysicalPrime P, a.1 ∈ groups →
      baseline a = 1 - (∑ j ∈ range (n + 2), (1 - physicalEndpointSchedule q (n + 1) j)) / a.2.val)
    (hb0 : ∀ a : PhysicalPrime P, a.1 ∈ groups → baseline a ≠ 0)
    (B : ℕ) (hB : (physicalPrimeGroups P groups).card ≤ B)
    (ρ : ℝ) (hρ : ρ ≠ 0) :
    physicalRootResidueModel V patterns C q ζ k K n =
      (∏ a ∈ physicalPrimeGroups P groups, baseline a : ℝ) *
        ∫ θ : ℝ in (0 : ℝ)..1,
          physicalRootNormalizedMixedScalar
            (P := P) (J := J) (ell := ell) (n := n) (B := B)
            groups e patterns C hC V q ζ k K θ
            (fun a => ((a.2.val : ℝ) * baseline a)⁻¹) ρ hP hdis := by
  refine (physical_root_residue_model_mixed_action
    groups e V patterns C hC q hq ζ k K hV hP hdis hk baseline hb hb0 B hB).trans ?_
  apply congrArg (fun z : ℂ => ((∏ a ∈ physicalPrimeGroups P groups, baseline a : ℝ) : ℂ) * z)
  trans (∫ θ : ℝ in (0 : ℝ)..1,
    physicalRootNormalizedMixedScalar
      (P := P) (J := J) (ell := ell) (n := n) (B := B)
      groups e patterns C hC V q ζ k K θ
      (fun a => ((a.2.val : ℝ) * baseline a)⁻¹) 1 hP hdis)
  · exact (physical_root_normalized_mixed_scalar_integral
      (P := P) (J := J) (ell := ell) (n := n) (B := B)
      groups e patterns C hC V q ζ k K
      (fun a => ((a.2.val : ℝ) * baseline a)⁻¹) 1 hP hdis 0 1
      (fun r => physical_root_mixed_scalar_theta_intervalIntegrable
        (P := P) (J := J) (ell := ell) (n := n) (B := B)
        groups e patterns C hC V q ζ k K
        (fun a => ((a.2.val : ℝ) * baseline a)⁻¹) 1 hP hdis hk
        (fun g => ne_of_gt (hV g)) one_ne_zero hB hq r 0 1)).symm
  · apply congrArg (fun f : ℝ → ℂ => ∫ θ : ℝ in (0 : ℝ)..1, f θ)
    funext θ
    exact physical_root_normalized_mixed_scalar_rho_eq
      (P := P) (J := J) (ell := ell) (n := n) (B := B)
      groups e patterns C hC V q ζ k K θ
      (fun a => ((a.2.val : ℝ) * baseline a)⁻¹) 1 ρ hP hdis hk
      (fun g => ne_of_gt (hV g)) one_ne_zero hρ hB hq
end Bounty
end
section
open Finset MeasureTheory
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_theta_integral_norm_le
    (F : ℝ → ℂ) (A t : ℝ) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (hF : ∀ θ ∈ Set.Icc (0 : ℝ) 1, ‖F θ‖ ≤ A) :
    ‖(t : ℂ) * ∫ θ : ℝ in (0 : ℝ)..1, F θ‖ ≤ A := by
  calc
    _ = t * ‖∫ θ : ℝ in (0 : ℝ)..1, F θ‖ := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg ht0]
    _ ≤ 1 * ‖∫ θ : ℝ in (0 : ℝ)..1, F θ‖ :=
      mul_le_mul_of_nonneg_right ht1 (norm_nonneg _)
    _ = ‖∫ θ : ℝ in (0 : ℝ)..1, F θ‖ := one_mul _
    _ ≤ A := by
      simpa only [sub_zero, abs_one, mul_one] using
        (intervalIntegral.norm_integral_le_of_norm_le_const
          (a := (0 : ℝ)) (b := 1) (fun θ hθ => hF θ (by
            have hθ' : θ ∈ Set.Ioc (0 : ℝ) 1 := by
              simpa only [Set.uIoc_of_le zero_le_one] using hθ
            exact ⟨hθ'.1.le, hθ'.2⟩)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_endpoint_baseline_product_bounds
    {N : ℕ} {P : Fin N → Finset ℕ} (groups : Finset (Fin N))
    (q : ℝ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (n : ℕ)
    (hP : ∀ g a, a ∈ P g → Nat.Prime a)
    (hsize : ∀ a : PhysicalPrime P, a.1 ∈ groups → 2 * (n + 2) ≤ a.2.val) :
    0 < ∏ a ∈ physicalPrimeGroups P groups,
        physicalEndpointBaseline q (n + 1) a.2.val ∧
      (∏ a ∈ physicalPrimeGroups P groups,
        physicalEndpointBaseline q (n + 1) a.2.val) ≤ 1 := by
  classical
  apply memory_baseline_prod_bounds
  intro a ha
  apply physical_endpoint_baseline_bounds hq0 hq1 (n + 1) a.2.val
    (hP a.1 a.2.val a.2.property).pos
  have hag : a.1 ∈ groups := by
    simpa only [physicalPrimeGroups, mem_filter, mem_univ, true_and] using ha
  simpa only [Nat.add_assoc] using hsize a hag
end Bounty
end
section
open Finset MeasureTheory
open scoped Classical
namespace Bounty
section Model
variable {I : Type} {N M J ell n : ℕ} {P : Fin N → Finset ℕ}
  [∀ a : PhysicalPrime P, NeZero a.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (V : Fin N → ℝ) (patterns : Finset I)
  (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (q : ℝ) (hq : 0 ≤ q) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (hV : ∀ g, 0 < V g) (hP : ∀ g a, a ∈ P g → Nat.Prime a)
  (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
  (hk : ∀ t < n + 1, ∀ i ∈ patterns, ∀ g a, a ∈ P g → ¬ (a : ℤ) ∣ k t i)
  (baseline : PhysicalPrime P → ℝ)
  (hb : ∀ a : PhysicalPrime P, a.1 ∈ groups →
    baseline a = 1 - (∑ j ∈ range (n + 2), (1 - physicalEndpointSchedule q (n + 1) j)) / a.2.val)
  (B : ℕ) (hB : (physicalPrimeGroups P groups).card ≤ B)
  (ρ : ℝ) (hρ : ρ ≠ 0)
include hq hV hk hb hB hρ
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_residue_model_norm_le_of_normalized_mixed_scalar
    (hb0 : ∀ a : PhysicalPrime P, a.1 ∈ groups → baseline a ≠ 0)
    (hprod0 : 0 ≤ ∏ a ∈ physicalPrimeGroups P groups, baseline a)
    (hprod1 : (∏ a ∈ physicalPrimeGroups P groups, baseline a) ≤ 1)
    (A : ℝ)
    (hscalar : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ‖physicalRootNormalizedMixedScalar
        (P := P) (J := J) (ell := ell) (n := n) (B := B)
        groups e patterns C hC V q ζ k K θ
        (fun a => ((a.2.val : ℝ) * baseline a)⁻¹) ρ hP hdis‖ ≤ A) :
    ‖physicalRootResidueModel V patterns C q ζ k K n‖ ≤ A := by
  rw [physical_root_residue_model_normalized_mixed_integral
    groups e V patterns C hC q hq ζ k K hV hP hdis hk baseline hb hb0 B hB ρ hρ]
  exact physical_root_theta_integral_norm_le _ A _ hprod0 hprod1 hscalar
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_residue_model_norm_le_of_large_primes
    (hq1 : q ≤ 1)
    (hsize : ∀ a : PhysicalPrime P, a.1 ∈ groups → 2 * (n + 2) ≤ a.2.val)
    (A : ℝ)
    (hscalar : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ‖physicalRootNormalizedMixedScalar
        (P := P) (J := J) (ell := ell) (n := n) (B := B)
        groups e patterns C hC V q ζ k K θ
        (fun a => ((a.2.val : ℝ) * baseline a)⁻¹) ρ hP hdis‖ ≤ A) :
    ‖physicalRootResidueModel V patterns C q ζ k K n‖ ≤ A := by
  classical
  have hb0 : ∀ a : PhysicalPrime P, a.1 ∈ groups → baseline a ≠ 0 := by
    intro a ha
    rw [hb a ha]
    change physicalEndpointBaseline q (n + 1) a.2.val ≠ 0
    exact ne_of_gt (physical_endpoint_baseline_pos hq hq1 (n + 1) a.2.val
      (hP a.1 a.2.val a.2.property).pos (hsize a ha))
  have hprod : (∏ a ∈ physicalPrimeGroups P groups, baseline a) =
      ∏ a ∈ physicalPrimeGroups P groups, physicalEndpointBaseline q (n + 1) a.2.val := by
    apply prod_congr rfl
    intro a ha
    apply hb a
    simpa only [physicalPrimeGroups, mem_filter, mem_univ, true_and] using ha
  have hbounds := physical_root_endpoint_baseline_product_bounds groups q hq hq1 n hP hsize
  rw [← hprod] at hbounds
  exact physical_root_residue_model_norm_le_of_normalized_mixed_scalar
    groups e V patterns C hC q hq ζ k K hV hP hdis hk baseline hb B hB ρ hρ
    hb0 hbounds.1.le hbounds.2 A hscalar
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_residue_model_norm_le_of_working_cap
    (hq1 : q ≤ 1)
    (hsize : ∀ a : PhysicalPrime P, a.1 ∈ groups → 2 * (n + 2) ≤ a.2.val)
    (b : ℕ) (capError workingBound : ℝ)
    (hcap : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ‖physicalRootNormalizedMixedScalar
          (P := P) (J := J) (ell := ell) (n := n) (B := B)
          groups e patterns C hC V q ζ k K θ
          (fun a => ((a.2.val : ℝ) * baseline a)⁻¹) ρ hP hdis -
        physicalRootNormalizedMixedScalar
          (P := P) (J := J) (ell := ell) (n := n) (B := b)
          groups e patterns C hC V q ζ k K θ
          (fun a => ((a.2.val : ℝ) * baseline a)⁻¹) ρ hP hdis‖ ≤ capError)
    (hworking : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ‖physicalRootNormalizedMixedScalar
        (P := P) (J := J) (ell := ell) (n := n) (B := b)
        groups e patterns C hC V q ζ k K θ
        (fun a => ((a.2.val : ℝ) * baseline a)⁻¹) ρ hP hdis‖ ≤ workingBound) :
    ‖physicalRootResidueModel V patterns C q ζ k K n‖ ≤ capError + workingBound := by
  apply physical_root_residue_model_norm_le_of_large_primes
    groups e V patterns C hC q hq ζ k K hV hP hdis hk baseline hb B hB ρ hρ hq1 hsize
  intro θ hθ
  have htriangle := norm_add_le
    (physicalRootNormalizedMixedScalar
        (P := P) (J := J) (ell := ell) (n := n) (B := B)
        groups e patterns C hC V q ζ k K θ
        (fun a => ((a.2.val : ℝ) * baseline a)⁻¹) ρ hP hdis -
      physicalRootNormalizedMixedScalar
        (P := P) (J := J) (ell := ell) (n := n) (B := b)
        groups e patterns C hC V q ζ k K θ
        (fun a => ((a.2.val : ℝ) * baseline a)⁻¹) ρ hP hdis)
    (physicalRootNormalizedMixedScalar
      (P := P) (J := J) (ell := ell) (n := n) (B := b)
      groups e patterns C hC V q ζ k K θ
      (fun a => ((a.2.val : ℝ) * baseline a)⁻¹) ρ hP hdis)
  rw [sub_add_cancel] at htriangle
  exact htriangle.trans (add_le_add (hcap θ hθ) (hworking θ hθ))
end Model
end Bounty
end
section
open Finset Filter
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_physical_root_residue_two_regime
    {budget E G Cv Ca Ch : ℝ}
    (hbudget : 0 ≤ budget) (hE : 0 ≤ E)
    (hD : 0 ≤ G + Ca + 6) (hgain : E + 1 + Cv + 2 ≤ G) :
    ∀ᶠ L : ℝ in atTop,
    ∀ (I : Type) (N M J ell n b B : ℕ) (P : Fin N → Finset ℕ)
      [∀ z : PhysicalPrime P, NeZero z.2.val]
      (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
      (V : Fin N → ℝ) (patterns : Finset I)
      (C : I → Fin N → Finset (Fin J))
      (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
      (q : ℝ) (ζ : ℕ → I → ℝ) (k : ℕ → I → ℤ)
      (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
        PhysicalAuxLabels P (C i) → ℂ)
      (_hV : ∀ g, 0 < V g) (hP : ∀ g p, p ∈ P g → Nat.Prime p)
      (hdis : Pairwise (fun g h => Disjoint (P g) (P h)))
      (_hk : ∀ time < n + 1, ∀ i ∈ patterns, ∀ g p, p ∈ P g → ¬ (p : ℤ) ∣ k time i)
      (baseline : PhysicalPrime P → ℝ)
      (_hb : ∀ p : PhysicalPrime P, p.1 ∈ groups →
        baseline p = 1 - (∑ j ∈ range (n + 2), (1 - physicalEndpointSchedule q (n + 1) j)) / p.2.val)
      (_hB : (physicalPrimeGroups P groups).card ≤ B)
      (ρ : ℝ) (_hρ : ρ ≠ 0)
      (encode : ((g : Fin M) × P (e.symm g).val) → ℤ)
      (_hinj : Function.Injective encode),
      let beta := fun p : PhysicalPrime P => ((p.2.val : ℝ) * baseline p)⁻¹
      let m := Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) b
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))
      let F := fun (θ : ℝ) (code : BirthForestCode m) =>
        physicalRootForestContribution groups e patterns C hC k V q ζ K θ
          (fun (g : Fin M) (p : P (e.symm g).val) => beta ⟨(e.symm g).val, p⟩)
          (fun j => physicalEndpointSchedule q (n + 1) j.val) ρ code
      let err := L ^ (-((E + 1) * ((n + 1 : ℕ) : ℝ)))
      0 ≤ q → q ≤ 1 →
      (∀ p : PhysicalPrime P, p.1 ∈ groups → 2 * (n + 2) ≤ p.2.val) →
      L ^ (1/2 : ℝ) ≤ ((n + 1 : ℕ) : ℝ) → (m : ℝ) ≤ L ^ (6 : ℝ) →
      ∀ H A ε : ℝ,
        0 ≤ H → H ≤ L ^ Ch → 0 ≤ A →
        A ≤ L ^ (budget * (((n + 1 : ℕ) : ℝ) + 1)) →
        0 ≤ ε → (m : ℝ) ^ 2 * ε ≤ Real.exp (-(L ^ (1/4 : ℝ))) →
        let cutoff := Nat.ceil (((2 * budget + ((E + 1) + 1) + 1) *
          ((n + 1 : ℕ) : ℝ) * Real.log L) / L ^ (1/4 : ℝ))
        (∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ code, birthForestRank code < cutoff →
          ‖F θ code‖ ≤ H * L ^ ((-G + Cv) * ((n + 1 : ℕ) : ℝ) + Cv +
            2 * birthForestRank code * (G + Ca))) →
        (∀ θ ∈ Set.Icc (0 : ℝ) 1, ∀ code, cutoff ≤ birthForestRank code →
          ‖F θ code‖ ≤ A * ε ^ birthForestRank code) →
        (∀ θ ∈ Set.Icc (0 : ℝ) 1,
          ‖physicalRootNormalizedMixedScalar (n := n) (B := B)
              groups e patterns C hC V q ζ k K θ beta ρ hP hdis -
            physicalRootNormalizedMixedScalar (n := n) (B := b)
              groups e patterns C hC V q ζ k K θ beta ρ hP hdis‖ ≤ err) →
        ‖physicalRootResidueModel V patterns C q ζ k K n‖ ≤ 2 * err := by
  filter_upwards [eventually_physical_root_scalar_two_regime
    (a := 1/2) (c := 1/4) (dimension := 6) (Ch := Ch)
    (by norm_num) (by norm_num) hbudget (by linarith : 0 ≤ E + 1)
    (by norm_num) hD hgain] with L hscalar
  intro I N M J ell n b B P _ groups e V patterns C hC q ζ k K hV hP hdis hk
    baseline hb hB ρ hρ encode hinj beta m F err hq0 hq1 hsize hN hm H A ε
    hH hHb hA hAb hε hεb cutoff hlow hhigh hcap
  have hworking : ∀ θ ∈ Set.Icc (0 : ℝ) 1,
      ‖physicalRootNormalizedMixedScalar (n := n) (B := b)
        groups e patterns C hC V q ζ k K θ beta ρ hP hdis‖ ≤ err := by
    intro θ hθ
    exact hscalar I N M J ell n b P groups e V patterns C hC q ζ k K θ beta ρ
      hP hdis encode hinj hN (L ^ (1/4 : ℝ)) H A ε le_rfl hm hH hHb hA hAb hε hεb
      (hlow θ hθ) (hhigh θ hθ)
  have h := physical_root_residue_model_norm_le_of_working_cap
    groups e V patterns C hC q hq0 ζ k K hV hP hdis hk baseline hb B hB ρ hρ
    hq1 hsize b err err hcap hworking
  simpa only [two_mul] using h
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
  (β : (g : Fin M) → P (e.symm g).val → ℝ)
  (retention : Fin (n + 2) → ℝ) (ρ : ℝ)
  (hPs : ∀ (s : ↥groupsᶜ) p, p ∈ P s.val → Nat.Prime p)
  (hPb : ∀ (g : Fin M) p, p ∈ P (e.symm g).val → Nat.Prime p)
  (hdis : ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (e.symm g).val))
variable (code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B))
    (encode : ((g : Fin M) × P (e.symm g).val) → ℤ)
    (ν : (Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))) ×
      Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))))) → ℝ)
variable [∀ g (p : P (e.symm g).val), NeZero p.val]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_fourier_ghost_row
    (j : Fin (n + 2))
    (f : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups e → ℂ) :
    physicalRootFourierRow groups e patterns C hC k V q ζ K θ β retention ρ hPs hPb hdis
      code encode ν (some (.inl j)) f =
    physicalSmallBigGhostAction
      (fun g => physicalGhostRetention (fun p : P (e.symm g).val => p.val) (retention j) ρ)
      (fun g => physicalGhostTermination (fun p : P (e.symm g).val => p.val) (retention j) ρ)
      (fun g => physicalGhostBirth (fun p : P (e.symm g).val => p.val) (retention j) ρ (V (e.symm g).val))
      (fun g => unrestrictedResidueWeight (fun p => β g p / V (e.symm g).val))
      (fun _ : Fin M => J + ell) B
      (physicalSmallBigGhostBirthPhase (fun _ : Fin M => J + ell) B
        (physicalSelectedGhostFourierObservable code ν encode j)) f := by
  funext s
  unfold physicalRootFourierRow
  rw [physical_mixed_word_row_ghost]
  unfold physicalSmallBigGhostAction
  rw [coupled_ghost_cutoff_eq_joint_event_sum]
  apply Finset.sum_congr
  · ext ev
    simp only [Finset.mem_univ]
  · intro ev _
    erw [physical_root_fourier_ghost_factor, physical_root_fourier_ghost_observable]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_fourier_ghost_row_symmetric
    (j : Fin (n + 2))
    (f : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups e → ℂ)
    (hf : ∀ s, ProductMemorySymmetric (fun x => f (s, x))) :
    ∀ s, ProductMemorySymmetric (fun x =>
      physicalRootFourierRow groups e patterns C hC k V q ζ K θ β retention ρ hPs hPb hdis
        code encode ν (some (.inl j)) f (s, x)) := by
  rw [physical_root_fourier_ghost_row]
  exact physical_small_big_ghost_birth_memory_symmetric _ _ _ _ _ _ _ f hf
end Root
end Bounty
end
section
open scoped Classical
namespace Bounty
section Ghost
variable {S : Type} [Fintype S] {N J ell n B : ℕ}
  {Ps : S → Finset ℕ} [∀ p : PhysicalPrime Ps, NeZero p.2.val]
  {P : Fin N → Finset ℕ} [∀ g (p : P g), NeZero p.val]
  (Vs : S → ℝ) (hVs : ∀ s, 0 < Vs s) (μ : ∀ g, P g → ℝ)
  (q ρ : ℝ) (V : Fin N → ℝ) (v vmax : ℝ)
  (hμ : ∀ g p, 0 < μ g p) (hmass : ∀ g, ∑ p, μ g p ≤ 2)
  (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hρ : 0 < ρ)
  (hV : ∀ g, 0 ≤ V g) (hVmax : ∀ g, V g ≤ vmax) (hv : 0 < v)
  (hD : q / ρ ^ 2 + ((1 - q) / ρ) / v ≤ 1)
  (hC : ∀ g, q / ρ ^ 2 + ((1 - q) * V g / ρ) / v ≤ 1)
  (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress
    (fun _ : Fin N => J + ell) B ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)))))
  (ν : (Fin (Fintype.card (FullMixedCommonBirthAddress
      (fun _ : Fin N => J + ell) B ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)))) ×
    Fin (Fintype.card (FullMixedCommonBirthAddress
      (fun _ : Fin N => J + ell) B ((List.range (4 * n + 1)).map (physicalSelectedFineTag n))))) → ℝ)
  (encode : ((g : Fin N) × P g) → ℤ) (j : Fin (n + 1))
  (f : PhysicalSmallBigState Ps J ell (CleanFullMemoryState P J ell B) → ℂ)
  (hf : ∀ s, ProductMemorySymmetric (fun x => f (s, x)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hVs hμ hmass hq0 hq1 hρ hV hVmax hv hD hC hf in
theorem physical_selected_ghost_fourier_energy_le :
    physicalSmallBigEnergy Vs (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
      (physicalSmallBigGhostAction
        (fun g => physicalGhostRetention (fun p : P g => p.val) q ρ)
        (fun g => physicalGhostTermination (fun p : P g => p.val) q ρ)
        (fun g => physicalGhostBirth (fun p : P g => p.val) q ρ (V g))
        (fun g => unrestrictedResidueWeight (μ g)) (fun _ : Fin N => J + ell) B
        (physicalSmallBigGhostBirthPhase (fun _ : Fin N => J + ell) B
          (physicalSelectedGhostFourierObservable code ν encode j)) f) ≤
      physicalGhostUniformEnergyBound ρ vmax v ^ N *
        physicalSmallBigEnergy Vs (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g))) f := by
  simpa only [Fintype.card_fin] using
    physical_small_big_ghost_phase_energy_le_uniform (fun g (p : P g) => p.val)
      Vs hVs μ q ρ V v vmax (fun _ : Fin N => J + ell) B
      hμ hmass hq0 hq1 hρ hV hVmax hv hD hC
      (physicalSmallBigGhostBirthPhase (fun _ : Fin N => J + ell) B
        (physicalSelectedGhostFourierObservable code ν encode j))
      (fun s e => physical_selected_ghost_fourier_observable_norm_le code ν encode j s.1
        (fun g => (s.2 g).1) (fun g => ⟨(e g).1.val, (e g).2.2⟩)) f hf
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hVs hμ hmass hq0 hq1 hρ hV hVmax hv hD hC hf in
theorem physical_selected_ghost_fourier_norm_le :
    cleanActiveNorm (physicalSmallBigMeasure Vs
      (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g))))
      (physicalSmallBigGhostAction
        (fun g => physicalGhostRetention (fun p : P g => p.val) q ρ)
        (fun g => physicalGhostTermination (fun p : P g => p.val) q ρ)
        (fun g => physicalGhostBirth (fun p : P g => p.val) q ρ (V g))
        (fun g => unrestrictedResidueWeight (μ g)) (fun _ : Fin N => J + ell) B
        (physicalSmallBigGhostBirthPhase (fun _ : Fin N => J + ell) B
          (physicalSelectedGhostFourierObservable code ν encode j)) f) ≤
      Real.sqrt (physicalGhostUniformEnergyBound ρ vmax v ^ N) *
        cleanActiveNorm (physicalSmallBigMeasure Vs
          (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))) f := by
  have h := physical_selected_ghost_fourier_energy_le Vs hVs μ q ρ V v vmax
    hμ hmass hq0 hq1 hρ hV hVmax hv hD hC code ν encode j f hf
  have hs := Real.sqrt_le_sqrt h
  have hK : 0 ≤ physicalGhostUniformEnergyBound ρ vmax v ^ N :=
    pow_nonneg (Real.exp_pos _).le _
  rwa [Real.sqrt_mul hK,
    physical_small_big_sqrt_energy_eq_norm, physical_small_big_sqrt_energy_eq_norm] at hs
end Ghost
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem clean_active_norm_fintype_eq {X : Type*} (a b : Fintype X)
    (w : X → ℝ) (f : X → ℂ) :
    @cleanActiveNorm X a w f = @cleanActiveNorm X b w f := by
  cases Subsingleton.elim a b
  rfl
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
  (β : (g : Fin M) → P (e.symm g).val → ℝ)
  (retention : Fin (n + 2) → ℝ) (ρ : ℝ)
  (hPs : ∀ (s : ↥groupsᶜ) p, p ∈ P s.val → Nat.Prime p)
  (hPb : ∀ (g : Fin M) p, p ∈ P (e.symm g).val → Nat.Prime p)
  (hdis : ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (e.symm g).val))
variable (code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B))
    (encode : ((g : Fin M) × P (e.symm g).val) → ℤ)
    (ν : (Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))) ×
      Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))))) → ℝ)
variable [∀ g (p : P (e.symm g).val), NeZero p.val]
variable [∀ z : PhysicalPrime (fun s : ↥groupsᶜ => P s.val), NeZero z.2.val]
  (hVs : ∀ s : ↥groupsᶜ, 0 < V s.val)
  (v vmax : ℝ)
  (hμ : ∀ g p, 0 < β g p / V (e.symm g).val)
  (hmass : ∀ g, ∑ p, β g p / V (e.symm g).val ≤ 2)
  (hρ : 0 < ρ) (hV : ∀ g : Fin M, 0 ≤ V (e.symm g).val)
  (hVmax : ∀ g : Fin M, V (e.symm g).val ≤ vmax) (hv : 0 < v)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
omit [∀ z : PhysicalPrime P, NeZero z.2.val] in
include hVs hμ hmass hρ hV hVmax hv in
theorem physical_root_selected_ghost_norm_le
    (j : Fin (n + 2))
    (hq0 : 0 ≤ retention j) (hq1 : retention j ≤ 1)
    (hD : retention j / ρ ^ 2 + ((1 - retention j) / ρ) / v ≤ 1)
    (hbirth : ∀ g : Fin M,
      retention j / ρ ^ 2 + ((1 - retention j) * V (e.symm g).val / ρ) / v ≤ 1)
    (f : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups e → ℂ)
    (hf : ∀ s, ProductMemorySymmetric (fun x => f (s, x))) :
    cleanActiveNorm (physicalSmallBigMeasure (fun s : ↥groupsᶜ => V s.val)
      (productMemoryWeight (fun g p => β g p / V (e.symm g).val)
        (fun g => unrestrictedResidueWeight (fun p => β g p / V (e.symm g).val))))
      (physicalSmallBigGhostAction
        (fun g => physicalGhostRetention (fun p : P (e.symm g).val => p.val) (retention j) ρ)
        (fun g => physicalGhostTermination (fun p : P (e.symm g).val => p.val) (retention j) ρ)
        (fun g => physicalGhostBirth (fun p : P (e.symm g).val => p.val) (retention j) ρ (V (e.symm g).val))
        (fun g => unrestrictedResidueWeight (fun p => β g p / V (e.symm g).val))
        (fun _ : Fin M => J + ell) B
        (physicalSmallBigGhostBirthPhase (fun _ : Fin M => J + ell) B
          (physicalSelectedGhostFourierObservable code ν encode j)) f) ≤
      Real.sqrt (physicalGhostUniformEnergyBound ρ vmax v ^ M) *
        cleanActiveNorm (physicalSmallBigMeasure (fun s : ↥groupsᶜ => V s.val)
          (productMemoryWeight (fun g p => β g p / V (e.symm g).val)
            (fun g => unrestrictedResidueWeight (fun p => β g p / V (e.symm g).val)))) f := by
  convert physical_selected_ghost_fourier_norm_le
    (S := ↥groupsᶜ) (Ps := fun s => P s.val) (P := fun g => P (e.symm g).val)
    (N := M) (n := n + 1) (J := J) (ell := ell) (B := B) (fun s : ↥groupsᶜ => V s.val) hVs
    (fun g p => β g p / V (e.symm g).val) (retention j) ρ (fun g => V (e.symm g).val)
    v vmax hμ hmass hq0 hq1 hρ hV hVmax hv hD hbirth code ν encode j f hf using 1
  · exact clean_active_norm_fintype_eq _ _ _ _
  · apply congrArg (fun y : ℝ => Real.sqrt (physicalGhostUniformEnergyBound ρ vmax v ^ M) * y)
    exact clean_active_norm_fintype_eq _ _ _ _
end Root
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
  (β : (g : Fin M) → P (e.symm g).val → ℝ)
  (retention : Fin (n + 2) → ℝ) (ρ : ℝ)
  (hPs : ∀ (s : ↥groupsᶜ) p, p ∈ P s.val → Nat.Prime p)
  (hPb : ∀ (g : Fin M) p, p ∈ P (e.symm g).val → Nat.Prime p)
  (hdis : ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (e.symm g).val))
variable (code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B))
    (encode : ((g : Fin M) × P (e.symm g).val) → ℤ)
    (ν : (Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))) ×
      Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))))) → ℝ)
variable [∀ g (p : P (e.symm g).val), NeZero p.val]
variable [∀ z : PhysicalPrime (fun s : ↥groupsᶜ => P s.val), NeZero z.2.val]
  (hVs : ∀ s : ↥groupsᶜ, 0 < V s.val)
  (v vmax : ℝ)
  (hμ : ∀ g p, 0 < β g p / V (e.symm g).val)
  (hmass : ∀ g, ∑ p, β g p / V (e.symm g).val ≤ 2)
  (hρ : 0 < ρ) (hV : ∀ g : Fin M, 0 ≤ V (e.symm g).val)
  (hVmax : ∀ g : Fin M, V (e.symm g).val ≤ vmax) (hv : 0 < v)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
include hVs hμ hmass hρ hV hVmax hv in
theorem physical_root_fourier_ghost_row_norm_le
    (j : Fin (n + 2))
    (hq0 : 0 ≤ retention j) (hq1 : retention j ≤ 1)
    (hD : retention j / ρ ^ 2 + ((1 - retention j) / ρ) / v ≤ 1)
    (hbirth : ∀ g : Fin M,
      retention j / ρ ^ 2 + ((1 - retention j) * V (e.symm g).val / ρ) / v ≤ 1)
    (f : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups e → ℂ)
    (hf : ∀ s, ProductMemorySymmetric (fun x => f (s, x))) :
    cleanActiveNorm (physicalSmallBigMeasure (fun s : ↥groupsᶜ => V s.val)
      (productMemoryWeight (fun g p => β g p / V (e.symm g).val)
        (fun g => unrestrictedResidueWeight (fun p => β g p / V (e.symm g).val))))
      (physicalRootFourierRow groups e patterns C hC k V q ζ K θ β retention ρ hPs hPb hdis
        code encode ν (some (.inl j)) f) ≤
      Real.sqrt (physicalGhostUniformEnergyBound ρ vmax v ^ M) *
        cleanActiveNorm (physicalSmallBigMeasure (fun s : ↥groupsᶜ => V s.val)
          (productMemoryWeight (fun g p => β g p / V (e.symm g).val)
            (fun g => unrestrictedResidueWeight (fun p => β g p / V (e.symm g).val)))) f := by
  let w : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups e → ℝ := physicalSmallBigMeasure (fun s : ↥groupsᶜ => V s.val)
    (productMemoryWeight (fun g p => β g p / V (e.symm g).val)
      (fun g => unrestrictedResidueWeight (fun p => β g p / V (e.symm g).val)))
  have heq := physical_root_fourier_ghost_row (n := n) (J := J) (ell := ell) (B := B) groups e patterns C hC k V q ζ K θ β retention ρ
    hPs hPb hdis code encode ν j f
  have hg := physical_root_selected_ghost_norm_le groups e V β retention ρ code encode ν
    hVs v vmax hμ hmass hρ hV hVmax hv j hq0 hq1 hD hbirth f hf
  exact (congrArg (cleanActiveNorm w) heq).le.trans hg
end Root
end Bounty
end
section
namespace Bounty
section Operators
variable {X : Type*} {n : ℕ}
  (row : Option (Fin (n + 1) ⊕ Fin n) → (X → ℂ) → X → ℂ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSelectedVisitOperator (i : ℕ) (f : X → ℂ) : X → ℂ :=
  if h : i < n + 1 then row (some (.inl ⟨i, h⟩)) f else f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSelectedEdgeOperator (i : ℕ) (f : X → ℂ) : X → ℂ :=
  if h : i < n then row none (row (some (.inr ⟨i, h⟩)) (row none f)) else f
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_operator_word_interleaved (f : X → ℂ) :
    finiteOperatorListAction row
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) f =
    finiteRowComposition (S := fun _ => X)
      (fun i u => physicalSelectedVisitOperator row i (physicalSelectedEdgeOperator row i u)) n
      (physicalSelectedVisitOperator row n f) := by
  have hcut (i : ℕ) : finiteRowBlockCut (fun _ => 4) i = 4 * i := by
    induction i with
    | zero => rfl
    | succ i ih => simp only [finiteRowBlockCut, ih]; omega
  have hlast : row (physicalSelectedFineTag n (4 * n)) f = physicalSelectedVisitOperator row n f := by
    have ht := physical_selected_fine_tag_visit (Fin.last n)
    change physicalSelectedFineTag n (4 * n) = some (.inl (Fin.last n)) at ht
    rw [ht]
    simp only [physicalSelectedVisitOperator, Nat.lt_succ_self, dif_pos]
    rfl
  rw [finite_operator_list_action_map, ← finite_row_composition_eq_operator_list,
    finite_row_composition_succ, hlast]
  have hg := finite_row_grouped_composition (S := fun _ => X)
    (fun i => row (physicalSelectedFineTag n i)) (fun _ => 4) n
    (physicalSelectedVisitOperator row n f)
  rw [hcut n] at hg
  rw [← hg]
  apply finite_row_composition_congr_before
  intro i hi u
  unfold finiteRowGrouped
  rw [hcut i]
  change row (physicalSelectedFineTag n (4 * i))
    (row (physicalSelectedFineTag n (4 * i + 1))
      (row (physicalSelectedFineTag n (4 * i + 2))
        (row (physicalSelectedFineTag n (4 * i + 3)) u))) = _
  rw [physical_selected_fine_tag_visit (⟨i, by omega⟩ : Fin (n + 1)),
    physical_selected_fine_tag_before_edge (⟨i, hi⟩ : Fin n),
    physical_selected_fine_tag_edge (⟨i, hi⟩ : Fin n),
    physical_selected_fine_tag_after_edge (⟨i, hi⟩ : Fin n)]
  simp only [physicalSelectedVisitOperator, physicalSelectedEdgeOperator,
    dif_pos hi, dif_pos (show i < n + 1 by omega)]
end Operators
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_row_function_norm_le {X : Type*}
    (normFn : (X → ℂ) → ℝ) (S : (X → ℂ) → Prop)
    (row : ℕ → (X → ℂ) → X → ℂ) (c : ℕ → ℝ) (n : ℕ)
    (hc : ∀ i < n, 0 ≤ c i)
    (hpres : ∀ i < n, ∀ f, S f → S (row i f))
    (hrow : ∀ i < n, ∀ f, S f → normFn (row i f) ≤ c i * normFn f)
    (f : X → ℂ) (hf : S f) :
    S (finiteRowComposition (S := fun _ => X) row n f) ∧
      normFn (finiteRowComposition (S := fun _ => X) row n f) ≤
        (∏ i ∈ range n, c i) * normFn f := by
  induction n generalizing f with
  | zero => simpa only [finiteRowComposition, range_zero, prod_empty, one_mul] using And.intro hf (le_refl _)
  | succ n ih =>
    have h := ih (fun i hi => hc i (Nat.lt_succ_of_lt hi))
      (fun i hi => hpres i (Nat.lt_succ_of_lt hi))
      (fun i hi => hrow i (Nat.lt_succ_of_lt hi)) (row n f)
      (hpres n (Nat.lt_succ_self n) f hf)
    refine ⟨h.1, h.2.trans ?_⟩
    rw [prod_range_succ, mul_assoc]
    exact mul_le_mul_of_nonneg_left (hrow n (Nat.lt_succ_self n) f hf)
      (prod_nonneg fun i hi => hc i (Nat.lt_succ_of_lt (mem_range.mp hi)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem function_interleaved_norm_le {X : Type*}
    (normFn : (X → ℂ) → ℝ) (S : (X → ℂ) → Prop)
    (E G : ℕ → (X → ℂ) → X → ℂ) (c : ℕ → ℝ) (n : ℕ) {M : ℝ}
    (hM : 0 ≤ M) (hc : ∀ i < n, 0 ≤ c i)
    (hEpres : ∀ i < n, ∀ f, S f → S (E i f))
    (hGpres : ∀ i ≤ n, ∀ f, S f → S (G i f))
    (hE : ∀ i < n, ∀ f, S f → normFn (E i f) ≤ c i * normFn f)
    (hG : ∀ i ≤ n, ∀ f, S f → normFn (G i f) ≤ M * normFn f)
    (f : X → ℂ) (hf : S f) :
    S (finiteRowComposition (S := fun _ => X) (fun i u => G i (E i u)) n (G n f)) ∧
      normFn (finiteRowComposition (S := fun _ => X) (fun i u => G i (E i u)) n (G n f)) ≤
        M ^ (n + 1) * (∏ i ∈ range n, c i) * normFn f := by
  have h := finite_row_function_norm_le normFn S (fun i u => G i (E i u))
    (fun i => M * c i) n (fun i hi => mul_nonneg hM (hc i hi))
    (fun i hi u hu => hGpres i (Nat.le_of_lt hi) _ (hEpres i hi u hu))
    (fun i hi u hu => (hG i (Nat.le_of_lt hi) _ (hEpres i hi u hu)).trans
      (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_left (hE i hi u hu) hM))
    (G n f) (hGpres n le_rfl f hf)
  refine ⟨h.1, h.2.trans ?_⟩
  calc
    (∏ i ∈ range n, M * c i) * normFn (G n f) ≤
        (∏ i ∈ range n, M * c i) * (M * normFn f) :=
      mul_le_mul_of_nonneg_left (hG n le_rfl f hf)
        (prod_nonneg fun i hi => mul_nonneg hM (hc i (mem_range.mp hi)))
    _ = _ := by
      rw [prod_mul_distrib]
      simp only [prod_const, card_range, pow_succ]
      ring
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem selected_word_low_rank_norm_le {X : Type*} {n : ℕ}
    (normFn : (X → ℂ) → ℝ) (hnorm : ∀ f, 0 ≤ normFn f) (S : (X → ℂ) → Prop)
    (row : Option (Fin (n + 1) ⊕ Fin n) → (X → ℂ) → X → ℂ)
    (bad : Finset (Fin n)) (r : ℕ) {q A M : ℝ}
    (hq : 0 < q) (hA : q ≤ A) (hM : 0 ≤ M) (hbad : bad.card ≤ 2 * r)
    (hEpres : ∀ j : Fin n, ∀ f, S f → S (row none (row (some (.inr j)) (row none f))))
    (hGpres : ∀ j : Fin (n + 1), ∀ f, S f → S (row (some (.inl j)) f))
    (hE : ∀ j : Fin n, ∀ f, S f →
      normFn (row none (row (some (.inr j)) (row none f))) ≤
        (if j ∈ bad then A else q) * normFn f)
    (hG : ∀ j : Fin (n + 1), ∀ f, S f → normFn (row (some (.inl j)) f) ≤ M * normFn f)
    (f : X → ℂ) (hf : S f) :
    S (finiteOperatorListAction row ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) f) ∧
      normFn (finiteOperatorListAction row ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)) f) ≤
        (M ^ (n + 1) * q ^ n * (A / q) ^ (2 * r)) * normFn f := by
  let c : ℕ → ℝ := fun i => if i ∈ bad.image Fin.val then A else q
  have hc (i : Fin n) : c i.val = if i ∈ bad then A else q := by
    simp only [c, mem_image, Fin.val_inj, exists_eq_right]
  have h := function_interleaved_norm_le normFn S
    (physicalSelectedEdgeOperator row) (physicalSelectedVisitOperator row) c n hM
    (fun _ _ => ite_nonneg (hq.le.trans hA) hq.le)
    (fun i hi u hu => by simpa only [physicalSelectedEdgeOperator, dif_pos hi] using hEpres ⟨i, hi⟩ u hu)
    (fun i hi u hu => by simpa only [physicalSelectedVisitOperator, dif_pos (Nat.lt_succ_of_le hi)] using hGpres ⟨i, Nat.lt_succ_of_le hi⟩ u hu)
    (fun i hi u hu => by simpa only [physicalSelectedEdgeOperator, dif_pos hi, hc ⟨i, hi⟩] using hE ⟨i, hi⟩ u hu)
    (fun i hi u hu => by simpa only [physicalSelectedVisitOperator, dif_pos (Nat.lt_succ_of_le hi)] using hG ⟨i, Nat.lt_succ_of_le hi⟩ u hu) f hf
  rw [← physical_selected_operator_word_interleaved] at h
  have hprod : (∏ i ∈ range n, c i) = q ^ n * (A / q) ^ bad.card := by
    rw [← Fin.prod_univ_eq_prod_range]
    simp_rw [hc]
    exact edge_scalar_product_eq bad hq.ne'
  refine ⟨h.1, h.2.trans ?_⟩
  rw [hprod, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (hnorm f)
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg (pow_nonneg hM _) (pow_nonneg hq.le _))
  exact pow_le_pow_right₀ ((le_div_iff₀ hq).mpr (by simpa only [one_mul] using hA)) hbad
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  [∀ z : PhysicalPrime P, NeZero z.2.val]
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ)
  (V : Fin N → ℝ) (q : ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (r : PhysicalGroupResidues P groupsᶜ) (θ : ℝ)
  (β : (g : Fin M) → P (e.symm g).val → ℝ)
  (retention : Fin (n + 2) → ℝ) (ρ : ℝ)
  (hPs : ∀ (s : ↥groupsᶜ) p, p ∈ P s.val → Nat.Prime p)
  (hPb : ∀ (g : Fin M) p, p ∈ P (e.symm g).val → Nat.Prime p)
  (hdis : ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (e.symm g).val))
variable (code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B))
    (encode : ((g : Fin M) × P (e.symm g).val) → ℤ)
    (ν : (Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))) ×
      Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))))) → ℝ)
end Root
end Bounty
end
end
