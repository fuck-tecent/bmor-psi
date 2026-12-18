import Conjectures.Erdos.P1057.Part074

universe u uA uE uF uG uJ uK uP uX uY v w z

section
section
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_full_prime_edge_eq_signed_action
    {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
    (groups : Finset (Fin N)) (reindex : {g // g ∉ groupsᶜ} ≃ Fin M)
    (V : Fin N → ℝ) (probes : Fin N → Finset (Fin J))
    (r t : Finset (Fin M)) (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ)
    (ζ : ℕ → ℝ) (k : ℕ → ℤ) (θ : ℝ)
    (baseline : (g : Fin M) → P (reindex.symm g).val → ℝ) (ρ : ℝ)
    (hPs : ∀ (a : ↥groupsᶜ) p, p ∈ P a.val → Nat.Prime p)
    (hPb : ∀ (g : Fin M) p, p ∈ P (reindex.symm g).val → Nat.Prime p)
    (hdis : ∀ (a : ↥groupsᶜ) (g : Fin M), Disjoint (P a.val) (P (reindex.symm g).val))
    [∀ g (p : P (reindex.symm g).val), NeZero p.val]
    (q : ℝ) (retention : Fin (n + 2) → ℝ) :
    let f := physicalReindexedBigEmbedding (fun g => g ∈ groupsᶜ) reindex
    let patterns := (univ : Finset (RepeatedBigPrimePatternIndex (ell := ell)
      probes (r.map f) (t.map f)))
    let C := repeatedBigPrimePatternCut (ell := ell) probes (r.map f) (t.map f)
    let ζroot := fun time (_ : RepeatedBigPrimePatternIndex (ell := ell)
      probes (r.map f) (t.map f)) => ζ time
    let kroot := fun time (_ : RepeatedBigPrimePatternIndex (ell := ell)
      probes (r.map f) (t.map f)) => k time
    let β := fun (g : Fin M) (p : P (reindex.symm g).val) =>
      ((p.val : ℝ)*baseline g p)⁻¹
    let hC : ∀ i : patterns, ∀ a : ↥groupsᶜ, C i.val a.val = ∅ :=
      fun i a => physical_root_prime_full_pattern_small_cut groups reindex probes r t i.val a
    let K := fun (time : ℕ)
      (i : RepeatedBigPrimePatternIndex (ell := ell) probes (r.map f) (t.map f))
      (L R : PhysicalMarkLists P J ell) (aux : PhysicalAuxLabels P (C i)) =>
      if time % 2 = 0 then
        (starRingEnd ℂ) (physicalRootPrimeKernel P V probes (r.map f) (t.map f)
          ((Finset.disjoint_map f).mpr hrt) Q h ξ i R L aux)
      else physicalRootPrimeKernel P V probes (r.map f) (t.map f)
        ((Finset.disjoint_map f).mpr hrt) Q h ξ i L R aux
    ∀ (decoration : ∀ tag s, PhysicalRootMixedEvent (P := P) (ell := ell) (n := n) (B := B)
      groups reindex patterns C kroot tag s → ℂ)
      (j : Fin (n + 1))
      (F : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups reindex → ℂ)
      (s : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups reindex),
    physicalRootOriginalRow groups reindex patterns C kroot V q β retention ρ
      (fun tag y ev => physicalRootMixedLocalPhase groups reindex patterns C hC kroot V
        ζroot K θ β ρ hPs hPb hdis tag (fun _ => ∅) y ev * decoration tag y ev)
      (some (.inr j)) F s =
    physicalMixedSignedPrimePatternAction (fun g => V (reindex.symm g).val) baseline ρ
      (fun a : ↥groupsᶜ => V a.val) q (fun g => probes (reindex.symm g).val)
      r t hrt Q h ξ (n-j.val) (k (n-j.val)) (fun _ => ∅)
      (fun i a y ev =>
        physicalMixedFullResidualPhase
          (repeatedBigPrimePatternCut (fun g => probes (reindex.symm g).val) r t i)
          (ζ (n-j.val)) θ (k (n-j.val)) cleanMixedSourceGate
          (cleanMixedTargetGate (fun _ => ∅)) a y ev *
        physicalMixedPhaseCutTransport
          (physical_root_prime_full_pattern_cut groups reindex probes r t i) (k (n-j.val))
          (fun a y ev => decoration (some (.inr j)) y
            ⟨physicalRootPrimeFullPatternEquiv groups reindex probes r t i,a,ev⟩) a y ev) F s := by
  intro f patterns C ζroot kroot β hC K decoration j F s
  erw [physical_root_prime_edge_row_eq_actions groups reindex V probes r t hrt Q h ξ
    patterns id hC ζroot kroot θ baseline ρ hPs hPb hdis q retention decoration j F s]
  erw [physical_mixed_coefficient_sum_reindex_cut
    (physicalRootPrimeFullPatternEquiv groups reindex probes r t)
    (fun i : patterns => fun g => C i.val (reindex.symm g).val)
    (repeatedBigPrimePatternCut (fun g => probes (reindex.symm g).val) r t)
    (fun i => physical_root_prime_full_pattern_cut groups reindex probes r t i)
    (fun _ => k (n-j.val)) (fun g => V (reindex.symm g).val) baseline ρ
    (fun a : ↥groupsᶜ => V a.val) q (fun _ => ∅)
    (fun i a y ev => physicalRootPrimeRowPhase groups reindex V probes r t hrt Q h ξ
      patterns id ζroot kroot θ (some (.inr j)) y ⟨i,a,ev⟩ *
      decoration (some (.inr j)) y ⟨i,a,ev⟩) F s]
  unfold physicalMixedSignedPrimePatternAction
  simp only [Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply congrArg (fun phase => physicalMixedCoefficientAction
    (repeatedBigPrimePatternCut (fun g => probes (reindex.symm g).val) r t i)
    (k (n-j.val)) (fun g => V (reindex.symm g).val) baseline ρ
    (fun a : ↥groupsᶜ => V a.val) q (fun _ => ∅) phase F s)
  have hphase := physical_root_baseForm_prime_phase groups reindex V probes r t hrt Q h ξ
    ζ k θ j i (fun a y ev => decoration (some (.inr j)) y
      ⟨physicalRootPrimeFullPatternEquiv groups reindex probes r t i,a,ev⟩)
  funext a y ev
  simpa only [mul_assoc] using congrFun (congrFun (congrFun hphase a) y) ev
end Bounty
end
end
section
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
theorem physical_root_fourier_edge_eq_original_row
    (j : Fin (n + 1))
    (f : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups e → ℂ) :
    physicalRootFourierRow groups e patterns C hC k V q ζ K θ β retention ρ hPs hPb hdis
      code encode ν (some (.inr j)) f =
    physicalRootOriginalRow groups e patterns C k V q β retention ρ
      (fun tag s ev =>
        physicalRootMixedLocalPhase groups e patterns C hC k V ζ K θ β ρ hPs hPb hdis
          tag (fun _ => ∅) s ev *
        physicalRootMixedFourierMultiplier groups e patterns C k code encode ν hPs hPb hdis
          tag s ev) (some (.inr j)) f := by
  funext s
  unfold physicalRootFourierRow physicalRootOriginalRow physicalMixedWordRow finiteLocalPhasedRow
  apply Finset.sum_congr rfl
  intro ev _
  rw [physical_root_fourier_edge_factor groups e patterns C hC k V ζ K θ β ρ
    code encode ν hPs hPb hdis j s ev]
end Root
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_projected_prime_edge_eq_signed_action
    {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
    [∀ z : PhysicalPrime P, NeZero z.2.val]
    (groups : Finset (Fin N)) (reindex : {g // g ∉ groupsᶜ} ≃ Fin M)
    (V : Fin N → ℝ) (probes : Fin N → Finset (Fin J))
    (r t : Finset (Fin M)) (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ)
    (ζ : ℕ → ℝ) (k : ℕ → ℤ) (θ : ℝ)
    (baseline : (g : Fin M) → P (reindex.symm g).val → ℝ) (ρ : ℝ)
    (hPs : ∀ (a : ↥groupsᶜ) p, p ∈ P a.val → Nat.Prime p)
    (hPb : ∀ (g : Fin M) p, p ∈ P (reindex.symm g).val → Nat.Prime p)
    (hdis : ∀ (a : ↥groupsᶜ) (g : Fin M), Disjoint (P a.val) (P (reindex.symm g).val))
    [∀ g (p : P (reindex.symm g).val), NeZero p.val]
    (q : ℝ) (retention : Fin (n + 2) → ℝ)
    (code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B))
    (encode : ((g : Fin M) × P (reindex.symm g).val) → ℤ)
    (ν : (Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))) ×
      Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))))) → ℝ) :
    let f := physicalReindexedBigEmbedding (fun g => g ∈ groupsᶜ) reindex
    let patterns := (univ : Finset (RepeatedBigPrimePatternIndex (ell := ell)
      probes (r.map f) (t.map f)))
    let C := repeatedBigPrimePatternCut (ell := ell) probes (r.map f) (t.map f)
    let ζroot := fun time (_ : RepeatedBigPrimePatternIndex (ell := ell)
      probes (r.map f) (t.map f)) => ζ time
    let kroot := fun time (_ : RepeatedBigPrimePatternIndex (ell := ell)
      probes (r.map f) (t.map f)) => k time
    let β := fun (g : Fin M) (p : P (reindex.symm g).val) =>
      ((p.val : ℝ)*baseline g p)⁻¹
    let hC : ∀ i : patterns, ∀ a : ↥groupsᶜ, C i.val a.val = ∅ :=
      fun i a => physical_root_prime_full_pattern_small_cut groups reindex probes r t i.val a
    let K := fun (time : ℕ)
      (i : RepeatedBigPrimePatternIndex (ell := ell) probes (r.map f) (t.map f))
      (L R : PhysicalMarkLists P J ell) (aux : PhysicalAuxLabels P (C i)) =>
      if time % 2 = 0 then
        (starRingEnd ℂ) (physicalRootPrimeKernel P V probes (r.map f) (t.map f)
          ((Finset.disjoint_map f).mpr hrt) Q h ξ i R L aux)
      else physicalRootPrimeKernel P V probes (r.map f) (t.map f)
        ((Finset.disjoint_map f).mpr hrt) Q h ξ i L R aux
    let decoration := physicalRootMixedFourierMultiplier groups reindex patterns C kroot
      code encode ν hPs hPb hdis
    let row := physicalRootFourierRow groups reindex patterns C hC kroot V q ζroot K θ β retention ρ
      hPs hPb hdis code encode ν
    ∀ (j : Fin (n + 1))
      (F : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups reindex → ℂ),
    row none (row (some (.inr j)) (row none F)) =
    physicalSmallBigJointAverage (
    physicalMixedSignedPrimePatternAction (fun g => V (reindex.symm g).val) baseline ρ
      (fun a : ↥groupsᶜ => V a.val) q (fun g => probes (reindex.symm g).val)
      r t hrt Q h ξ (n-j.val) (k (n-j.val)) (fun _ => ∅)
      (fun i a y ev =>
        physicalMixedFullResidualPhase
          (repeatedBigPrimePatternCut (fun g => probes (reindex.symm g).val) r t i)
          (ζ (n-j.val)) θ (k (n-j.val)) cleanMixedSourceGate
          (cleanMixedTargetGate (fun _ => ∅)) a y ev *
        physicalMixedPhaseCutTransport
          (physical_root_prime_full_pattern_cut groups reindex probes r t i) (k (n-j.val))
          (fun a y ev => decoration (some (.inr j)) y
            ⟨physicalRootPrimeFullPatternEquiv groups reindex probes r t i,a,ev⟩) a y ev) (physicalSmallBigJointAverage F)) := by
  intro f patterns C ζroot kroot β hC K decoration row j F
  dsimp only [row]
  simp only [physical_root_fourier_permutation_row]
  apply congrArg physicalSmallBigJointAverage
  rw [physical_root_fourier_edge_eq_original_row]
  funext s
  exact physical_root_full_prime_edge_eq_signed_action groups reindex V probes r t hrt Q h ξ
    ζ k θ baseline ρ hPs hPb hdis q retention decoration j (physicalSmallBigJointAverage F) s
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_untouched_prime_edge_eq_signed_action
    {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
    [∀ z : PhysicalPrime P, NeZero z.2.val]
    (groups : Finset (Fin N)) (reindex : {g // g ∉ groupsᶜ} ≃ Fin M)
    (V : Fin N → ℝ) (probes : Fin N → Finset (Fin J))
    (r t : Finset (Fin M)) (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ)
    (ζ : ℕ → ℝ) (k : ℕ → ℤ) (θ : ℝ)
    (baseline : (g : Fin M) → P (reindex.symm g).val → ℝ) (ρ : ℝ)
    (hPs : ∀ (a : ↥groupsᶜ) p, p ∈ P a.val → Nat.Prime p)
    (hPb : ∀ (g : Fin M) p, p ∈ P (reindex.symm g).val → Nat.Prime p)
    (hdis : ∀ (a : ↥groupsᶜ) (g : Fin M), Disjoint (P a.val) (P (reindex.symm g).val))
    [∀ g (p : P (reindex.symm g).val), NeZero p.val]
    (q : ℝ) (retention : Fin (n + 2) → ℝ)
    (code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B))
    (encode : ((g : Fin M) × P (reindex.symm g).val) → ℤ)
    (ν : (Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))) ×
      Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))))) → ℝ) :
    let f := physicalReindexedBigEmbedding (fun g => g ∈ groupsᶜ) reindex
    let patterns := (univ : Finset (RepeatedBigPrimePatternIndex (ell := ell)
      probes (r.map f) (t.map f)))
    let C := repeatedBigPrimePatternCut (ell := ell) probes (r.map f) (t.map f)
    let ζroot := fun time (_ : RepeatedBigPrimePatternIndex (ell := ell)
      probes (r.map f) (t.map f)) => ζ time
    let kroot := fun time (_ : RepeatedBigPrimePatternIndex (ell := ell)
      probes (r.map f) (t.map f)) => k time
    let β := fun (g : Fin M) (p : P (reindex.symm g).val) =>
      ((p.val : ℝ)*baseline g p)⁻¹
    let hC : ∀ i : patterns, ∀ a : ↥groupsᶜ, C i.val a.val = ∅ :=
      fun i a => physical_root_prime_full_pattern_small_cut groups reindex probes r t i.val a
    let K := fun (time : ℕ)
      (i : RepeatedBigPrimePatternIndex (ell := ell) probes (r.map f) (t.map f))
      (L R : PhysicalMarkLists P J ell) (aux : PhysicalAuxLabels P (C i)) =>
      if time % 2 = 0 then
        (starRingEnd ℂ) (physicalRootPrimeKernel P V probes (r.map f) (t.map f)
          ((Finset.disjoint_map f).mpr hrt) Q h ξ i R L aux)
      else physicalRootPrimeKernel P V probes (r.map f) (t.map f)
        ((Finset.disjoint_map f).mpr hrt) Q h ξ i L R aux
    let row := physicalRootFourierRow groups reindex patterns C hC kroot V q ζroot K θ β retention ρ
      hPs hPb hdis code encode ν
    ∀ (j : Fin (n + 1)),
      j ∉ physicalSelectedAffectedEdges (fun _ : Fin M => J + ell) B (n + 1) code →
      ∀ (F : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups reindex → ℂ),
    row none (row (some (.inr j)) (row none F)) =
    physicalSmallBigJointAverage (
    physicalMixedSignedPrimePatternAction (fun g => V (reindex.symm g).val) baseline ρ
      (fun a : ↥groupsᶜ => V a.val) q (fun g => probes (reindex.symm g).val)
      r t hrt Q h ξ (n-j.val) (k (n-j.val)) (fun _ => ∅)
      (fun i a y ev =>
        physicalMixedFullResidualPhase
          (repeatedBigPrimePatternCut (fun g => probes (reindex.symm g).val) r t i)
          (ζ (n-j.val)) θ (k (n-j.val)) cleanMixedSourceGate
          (cleanMixedTargetGate (fun _ => ∅)) a y ev) (physicalSmallBigJointAverage F)) := by
  intro f patterns C ζroot kroot β hC K row j hj F
  refine (physical_root_projected_prime_edge_eq_signed_action groups reindex V probes r t hrt
    Q h ξ ζ k θ baseline ρ hPs hPb hdis q retention code encode ν j F).trans ?_
  apply congrArg physicalSmallBigJointAverage
  congr 1
  funext i a y ev
  rw [physical_mixed_phase_cut_transport_apply_reverse]
  erw [physical_root_fourier_edge_multiplier_untouched groups reindex patterns C kroot
    code encode ν hPs hPb hdis j hj]
  exact mul_one _
end Bounty
end
section
open scoped Classical
namespace Bounty
section Observable
variable {S : Type} {N J ell n B : ℕ} {Ps : S → Finset ℕ}
  {P : Fin N → Finset ℕ}
  (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress
    (fun _ : Fin N => J + ell) B ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)))))
  (ν : (Fin (Fintype.card (FullMixedCommonBirthAddress
      (fun _ : Fin N => J + ell) B ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)))) ×
    Fin (Fintype.card (FullMixedCommonBirthAddress
      (fun _ : Fin N => J + ell) B ((List.range (4 * n + 1)).map (physicalSelectedFineTag n))))) → ℝ)
  (encode : ((g : Fin N) × P g) → ℤ)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSelectedEdgeFourierObservable
    (C : Fin N → Finset (Fin J)) (j : Fin n) :
    PhysicalBareResidueState Ps J ell → PhysicalBareResidueState Ps J ell →
    (∀ g, Fin (J + ell) → P g) → (∀ g, Fin (J + ell) → P g) →
    (∀ g, EdgeDrawObservation (P g) (physicalFullSharedIndices (ell := ell) (C g))ᶜ.card) → ℂ :=
  fun _ _ _ _ draw => physicalSelectedBirthMultiplier (fun _ : Fin N => J + ell) B n
    code ν encode (some (.inr j))
    (commonForestEdgeLabels (fun (_ : Fin n) g => physicalFullSharedIndices (ell := ell) (C g)) B j draw)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def physicalSelectedGhostFourierObservable (j : Fin (n + 1)) :
    PhysicalBareResidueState Ps J ell → (∀ g, Fin (J + ell) → P g) →
    (∀ g, FiniteOrderedTuple (UnrestrictedResidueParticle (fun p : P g => p.val))) → ℂ :=
  fun _ _ born => physicalSelectedBirthMultiplier (fun _ : Fin N => J + ell) B n
    code ν encode (some (.inl j))
    (fun a => if h : a.2.val < (born a.1).1 then some ⟨a.1, ((born a.1).2 ⟨a.2.val, h⟩).1⟩
      else none)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_selected_ghost_fourier_observable_norm_le
    (j : Fin (n + 1)) (s : PhysicalBareResidueState Ps J ell)
    (active : ∀ g, Fin (J + ell) → P g)
    (born : ∀ g, FiniteOrderedTuple (UnrestrictedResidueParticle (fun p : P g => p.val))) :
    ‖physicalSelectedGhostFourierObservable code ν encode j s active born‖ ≤ 1 :=
  physical_selected_birth_multiplier_norm_le _ _ _ _ _ _ _ _
end Observable
end Bounty
end
section
open scoped Classical
namespace Bounty
section Birth
variable {J K : Type*} {N : ℕ} {P : Fin N → Type*}
  (n : ∀ g, P g → ℕ) {M : Fin N → ℕ}
  (S : K → ∀ g, Finset (Fin (M g))) (B : ℕ)
  (A : ∀ k, SharedActiveLabels P (S k) → Type*)
  (Δ Δ' D D' : ∀ k c, A k c → Fin N → ℤ)
  (hΔ : ∀ k, Δ k = Δ' k)
  (hD : ∀ k c a g p, ((n g p : ℤ) ∣ D k c a g ↔ (n g p : ℤ) ∣ D' k c a g))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_permutation_parameter_birth_data
    (tag : Option (J ⊕ K))
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullPermutationMixedEvent n S B A Δ D tag x)
    (a : FullMixedLocalBirthAddress S B tag) :
    fullMixedEventBornData n S B A Δ' D' tag x
      (fullPermutationParameterEventEquiv n S B A Δ Δ' D D' hΔ hD tag x e) a =
      fullMixedEventBornData n S B A Δ D tag x e a := by
  have he : Δ = Δ' := funext hΔ
  subst Δ'
  cases tag with
  | none => exact Fin.elim0 a.2
  | some tag => cases tag <;> rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_permutation_parameter_birth_label
    (tag : Option (J ⊕ K))
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullPermutationMixedEvent n S B A Δ D tag x)
    (a : FullMixedLocalBirthAddress S B tag) :
    fullMixedEventBirthLabel n S B A Δ' D' tag x
      (fullPermutationParameterEventEquiv n S B A Δ Δ' D D' hΔ hD tag x e) a =
      fullMixedEventBirthLabel n S B A Δ D tag x e a := by
  unfold fullMixedEventBirthLabel
  rw [full_permutation_parameter_birth_data]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem full_permutation_parameter_common_birth_label
    (tag : Option (J ⊕ K))
    (x : ProductBoundedOrderedState P (fun g => UnrestrictedResidueParticle (n g)) M B)
    (e : FullPermutationMixedEvent n S B A Δ D tag x)
    (a : FullMixedCommonLocalAddress M B tag) :
    fullMixedCommonEventBirthLabel n S B A Δ' D' tag x
      (fullPermutationParameterEventEquiv n S B A Δ Δ' D D' hΔ hD tag x e) a =
      fullMixedCommonEventBirthLabel n S B A Δ D tag x e a := by
  rw [full_mixed_common_event_label_extension, full_mixed_common_event_label_extension]
  apply congrArg (fun f => optionalBirthExtension (fullMixedCommonLocalEmbedding S B tag) f a)
  funext b
  exact full_permutation_parameter_birth_label n S B A Δ Δ' D D' hΔ hD tag x e b
end Birth
end Bounty
end
section
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_event_path_occurrence_cast {K : Type uK} {X : Type uX}
    (E : K → X → Type uE) (t : ∀ k x, E k x → X) (ks : List K)
    {x y : X} (h : x = y) (p : FiniteEventPath E t ks x) (i : Fin ks.length) :
    finiteEventPathOccurrence E t ks y (cast (congrArg (FiniteEventPath E t ks) h) p) i =
      finiteEventPathOccurrence E t ks x p i := by
  cases h
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_event_path_equiv_occurrence {K : Type uK} {X : Type uX} {Y : Type uY}
    (E : K → X → Type uE) (F : K → Y → Type uF)
    (t : ∀ k x, E k x → X) (u : ∀ k y, F k y → Y)
    (e : X → Y) (δ : ∀ k x, E k x ≃ F k (e x))
    (ht : ∀ k x a, e (t k x a) = u k (e x) (δ k x a))
    (ks : List K) (x : X) (p : FiniteEventPath E t ks x) (i : Fin ks.length) :
    finiteEventPathOccurrence F u ks (e x) (finiteEventPathEquiv E F t u e δ ht ks x p) i =
      let a := finiteEventPathOccurrence E t ks x p i
      ⟨e a.1, δ (ks.get i) a.1 a.2⟩ := by
  induction ks generalizing x with
  | nil => exact Fin.elim0 i
  | cons k ks ih =>
    rcases p with ⟨a, p⟩
    refine Fin.cases ?_ (fun j => ?_) i
    · rfl
    · change finiteEventPathOccurrence F u ks _
        (cast (congrArg (FiniteEventPath F u ks) (ht k x a))
          (finiteEventPathEquiv E F t u e δ ht ks (t k x a) p)) j = _
      rw [finite_event_path_occurrence_cast F u ks (ht k x a)]
      exact ih _ p j
end Bounty
end
section
open Finset
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem finite_event_local_phase_equiv
    {K X Y : Type*} (E : K → X → Type*) (F : K → Y → Type*)
    (t : ∀ k x, E k x → X) (u : ∀ k y, F k y → Y)
    (e : X → Y) (δ : ∀ k x, E k x ≃ F k (e x))
    (ht : ∀ k x a, e (t k x a) = u k (e x) (δ k x a))
    (phase : ∀ k x, E k x → ℂ) (phase' : ∀ k y, F k y → ℂ)
    (hp : ∀ k x a, phase' k (e x) (δ k x a) = phase k x a)
    (ks : List K) (x : X) (p : FiniteEventPath E t ks x) :
    finiteEventLocalPhase F u phase' ks (e x) (finiteEventPathEquiv E F t u e δ ht ks x p) =
      finiteEventLocalPhase E t phase ks x p := by
  rw [finite_event_local_phase_occurrences, finite_event_local_phase_occurrences]
  apply prod_congr rfl
  intro i _
  rw [finite_event_path_equiv_occurrence]
  exact hp _ _ _
end Bounty
end
section
namespace Bounty
section Parameter
variable {S I : Type} {Ps : S → Finset ℕ} {J ell N n : ℕ} {P : Fin N → Type}
  (sizes : ∀ g, P g → ℕ) {M : Fin N → ℕ}
  (shared : PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := Fin n) →
    ∀ g, Finset (Fin (M g))) (B : ℕ)
  (aux : ∀ k, SharedActiveLabels P (shared k) → Type)
  (Δ Δ' D D' : ∀ k c, aux k c → Fin N → ℤ)
  (hΔ : ∀ k, Δ k = Δ' k)
  (hD : ∀ k c a g p, ((sizes g p : ℤ) ∣ D k c a g ↔ (sizes g p : ℤ) ∣ D' k c a g))
  (residual : ∀ (tag : Option (Fin (n + 1) ⊕
      PhysicalMixedBigKey (Ps := Ps) (J := J) (ell := ell) (I := I) (K := Fin n))) x,
    FullPermutationMixedEvent sizes shared B aux Δ' D' tag x → ℂ)
  (code : BirthForestCode (Fintype.card (FullMixedCommonBirthAddress M B
    ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)))))
  (ν : (Fin (Fintype.card (FullMixedCommonBirthAddress M B
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n)))) ×
    Fin (Fintype.card (FullMixedCommonBirthAddress M B
      ((List.range (4 * n + 1)).map (physicalSelectedFineTag n))))) → ℝ)
  (encode : Sigma P → ℤ)
end Parameter
end Bounty
end
section
open scoped Classical
namespace Bounty
section Root
variable {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
  (groups : Finset (Fin N)) (e : {g // g ∉ groupsᶜ} ≃ Fin M)
  (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
  (hC : ∀ i : patterns, ∀ g : ↥groupsᶜ, C i.val g.val = ∅)
  (k : ℕ → I → ℤ) (V : Fin N → ℝ) (ζ : ℕ → I → ℝ)
  (K : ∀ (_ : ℕ) i, PhysicalMarkLists P J ell → PhysicalMarkLists P J ell →
    PhysicalAuxLabels P (C i) → ℂ)
  (θ : ℝ) (β : (g : Fin M) → P (e.symm g).val → ℝ) (ρ : ℝ)
variable (code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B))
    (encode : ((g : Fin M) × P (e.symm g).val) → ℤ)
    (ν : (Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))) ×
      Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))))) → ℝ)
variable (hPs : ∀ (s : ↥groupsᶜ) p, p ∈ P s.val → Nat.Prime p)
  (hPb : ∀ (g : Fin M) p, p ∈ P (e.symm g).val → Nat.Prime p)
  (hdis : ∀ (s : ↥groupsᶜ) (g : Fin M), Disjoint (P s.val) (P (e.symm g).val))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_fourier_edge_observable
    (j : Fin (n + 1))
    (s : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups e)
    (ev : PhysicalRootMixedEvent groups e patterns C k (some (.inr j)) s) :
    physicalRootMixedFourierMultiplier groups e patterns C k code encode ν hPs hPb hdis
        (some (.inr j)) s ev =
    physicalMixedCoefficientObservablePhase (fun g => C ev.1.val (e.symm g).val)
      (k (n - j.val) ev.1.val) ev.2.1
      (physicalSelectedEdgeFourierObservable code ν encode
        (fun g => C ev.1.val (e.symm g).val) j) s ev.2.2 := by
  unfold physicalRootMixedFourierMultiplier physicalMixedBigLocalPullback
    physicalRootPlannedFourierMultiplier physicalRootEffectiveFourierMultiplier
  dsimp only [physicalSelectedDecoratedPhase]
  simp only [one_mul]
  unfold physicalMixedEffectiveBigEventEquiv
  simp_rw [full_permutation_parameter_common_birth_label]
  dsimp only [physicalMixedBigEventTag, physicalMixedBigEventProjection,
    physicalMixedBigTagErase, physicalMixedTagBirthAddressEquiv, Equiv.refl_apply]
  erw [full_mixed_common_edge_labels_eq_observation]
  rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_fourier_ghost_observable
    (j : Fin (n + 2))
    (s : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups e)
    (ev : PhysicalRootMixedEvent groups e patterns C k (some (.inl j)) s) :
    physicalRootMixedFourierMultiplier groups e patterns C k code encode ν hPs hPb hdis
        (some (.inl j)) s ev =
    physicalSmallBigGhostBirthPhase (fun _ : Fin M => J + ell) B
      (physicalSelectedGhostFourierObservable code ν encode j) s ev := by
  unfold physicalRootMixedFourierMultiplier physicalMixedBigLocalPullback
    physicalRootPlannedFourierMultiplier physicalRootEffectiveFourierMultiplier
  dsimp only [physicalSelectedDecoratedPhase]
  simp only [one_mul]
  unfold physicalMixedEffectiveBigEventEquiv
  simp_rw [full_permutation_parameter_common_birth_label]
  dsimp only [physicalMixedBigEventTag, physicalMixedBigEventProjection,
    physicalMixedBigTagErase, physicalMixedTagBirthAddressEquiv, Equiv.refl_apply]
  erw [full_mixed_common_ghost_labels_eq_observation]
  rfl
end Root
end Bounty
end
section
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_fourier_edge_reindex
    {I : Type} {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
    (groups : Finset (Fin N)) (index : {g // g ∉ groupsᶜ} ≃ Fin M)
    (patterns : Finset I) (C : I → Fin N → Finset (Fin J))
    (k : ℕ → I → ℤ)
    [∀ g (p : P (index.symm g).val), NeZero p.val]
    (code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B))
    (encode : ((g : Fin M) × P (index.symm g).val) → ℤ)
    (ν : (Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))) ×
      Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))))) → ℝ)
    (hPs : ∀ (a : ↥groupsᶜ) p, p ∈ P a.val → Nat.Prime p)
    (hPb : ∀ (g : Fin M) p, p ∈ P (index.symm g).val → Nat.Prime p)
    (hdis : ∀ (a : ↥groupsᶜ) (g : Fin M), Disjoint (P a.val) (P (index.symm g).val))
    (j : Fin (n + 1))
    (s : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups index)
    (τ : ∀ g, Equiv.Perm (Fin (s.2 g).2.1.val))
    (ev : PhysicalRootMixedEvent groups index patterns C k (some (.inr j)) s) :
    physicalRootMixedFourierMultiplier groups index patterns C k code encode ν hPs hPb hdis
      (some (.inr j)) (s.1, productMemoryReindex s.2 τ)
      ⟨ev.1, ev.2.1, physicalMixedCoefficientReindex
        (fun g => C ev.1.val (index.symm g).val) (k (n - j.val) ev.1.val) ev.2.1 s τ ev.2.2⟩ =
    physicalRootMixedFourierMultiplier groups index patterns C k code encode ν hPs hPb hdis
      (some (.inr j)) s ev := by
  refine (physical_root_fourier_edge_observable groups index patterns C k code encode ν
    hPs hPb hdis j (s.1, productMemoryReindex s.2 τ)
    ⟨ev.1, ev.2.1, physicalMixedCoefficientReindex
      (fun g => C ev.1.val (index.symm g).val) (k (n - j.val) ev.1.val) ev.2.1 s τ ev.2.2⟩).trans ?_
  exact (physical_mixed_coefficient_observable_reindex
    (fun g => C ev.1.val (index.symm g).val) (k (n - j.val) ev.1.val) ev.2.1
    (physicalSelectedEdgeFourierObservable code ν encode
      (fun g => C ev.1.val (index.symm g).val) j) s τ ev.2.2).trans
    (physical_root_fourier_edge_observable groups index patterns C k code encode ν
      hPs hPb hdis j s ev).symm
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_root_projected_prime_edge_memory_symmetric
    {N M J ell n B : ℕ} {P : Fin N → Finset ℕ}
    [∀ z : PhysicalPrime P, NeZero z.2.val]
    (groups : Finset (Fin N)) (reindex : {g // g ∉ groupsᶜ} ≃ Fin M)
    (V : Fin N → ℝ) (probes : Fin N → Finset (Fin J))
    (r t : Finset (Fin M)) (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ)
    (ζ : ℕ → ℝ) (k : ℕ → ℤ) (θ : ℝ)
    (baseline : (g : Fin M) → P (reindex.symm g).val → ℝ) (ρ : ℝ)
    (hPs : ∀ (a : ↥groupsᶜ) p, p ∈ P a.val → Nat.Prime p)
    (hPb : ∀ (g : Fin M) p, p ∈ P (reindex.symm g).val → Nat.Prime p)
    (hdis : ∀ (a : ↥groupsᶜ) (g : Fin M), Disjoint (P a.val) (P (reindex.symm g).val))
    [∀ g (p : P (reindex.symm g).val), NeZero p.val]
    (q : ℝ) (retention : Fin (n + 2) → ℝ)
    (code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B))
    (encode : ((g : Fin M) × P (reindex.symm g).val) → ℤ)
    (ν : (Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))) ×
      Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))))) → ℝ) :
    let f := physicalReindexedBigEmbedding (fun g => g ∈ groupsᶜ) reindex
    let patterns := (univ : Finset (RepeatedBigPrimePatternIndex (ell := ell)
      probes (r.map f) (t.map f)))
    let C := repeatedBigPrimePatternCut (ell := ell) probes (r.map f) (t.map f)
    let ζroot := fun time (_ : RepeatedBigPrimePatternIndex (ell := ell)
      probes (r.map f) (t.map f)) => ζ time
    let kroot := fun time (_ : RepeatedBigPrimePatternIndex (ell := ell)
      probes (r.map f) (t.map f)) => k time
    let β := fun (g : Fin M) (p : P (reindex.symm g).val) =>
      ((p.val : ℝ)*baseline g p)⁻¹
    let hC : ∀ i : patterns, ∀ a : ↥groupsᶜ, C i.val a.val = ∅ :=
      fun i a => physical_root_prime_full_pattern_small_cut groups reindex probes r t i.val a
    let K := fun (time : ℕ)
      (i : RepeatedBigPrimePatternIndex (ell := ell) probes (r.map f) (t.map f))
      (L R : PhysicalMarkLists P J ell) (aux : PhysicalAuxLabels P (C i)) =>
      if time % 2 = 0 then
        (starRingEnd ℂ) (physicalRootPrimeKernel P V probes (r.map f) (t.map f)
          ((Finset.disjoint_map f).mpr hrt) Q h ξ i R L aux)
      else physicalRootPrimeKernel P V probes (r.map f) (t.map f)
        ((Finset.disjoint_map f).mpr hrt) Q h ξ i L R aux
    let row := physicalRootFourierRow groups reindex patterns C hC kroot V q ζroot K θ β retention ρ
      hPs hPb hdis code encode ν
    ∀ (j : Fin (n + 1))
      (F : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups reindex → ℂ),
      (∀ s, ProductMemorySymmetric (fun x => F (s,x))) →
      ∀ s, ProductMemorySymmetric (fun x =>
        row none (row (some (.inr j)) (row none F)) (s,x)) := by
  intro f patterns C ζroot kroot β hC K row j F hF
  have hedge := physical_root_projected_prime_edge_eq_signed_action
    groups reindex V probes r t hrt Q h ξ ζ k θ baseline ρ hPs hPb hdis
    q retention code encode ν j F
  change row none (row (some (.inr j)) (row none F)) = _ at hedge
  rw [hedge]
  apply physical_small_big_joint_average_memory_symmetric
  apply physical_mixed_signed_prime_pattern_memory_symmetric
  · intro i a y τ ev
    apply congrArg₂ (fun z w : ℂ => z * w)
    · exact physical_mixed_concrete_residual_reindex _ (ζ (n-j.val)) θ
        (k (n-j.val)) (fun _ => ∅) a y τ ev
    · apply physical_mixed_phase_cut_transport_reindex
      intro a' y' τ' ev'
      exact physical_root_fourier_edge_reindex groups reindex patterns C kroot
        code encode ν hPs hPb hdis j y' τ'
        ⟨physicalRootPrimeFullPatternEquiv groups reindex probes r t i, a', ev'⟩
  · exact physical_small_big_joint_average_memory_symmetric F hF
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_physical_root_projected_prime_edge_norm_bound
    {q vs : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hvs : 0 < vs) (ell : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀
    {N M J n B : ℕ} {P : Fin N → Finset ℕ}
    [∀ z : PhysicalPrime P, NeZero z.2.val]
    (groups : Finset (Fin N)) (reindex : {g // g ∉ groupsᶜ} ≃ Fin M)
    [∀ z : PhysicalPrime (fun a : ↥groupsᶜ => P a.val), NeZero z.2.val]
    (V : Fin N → ℝ) (probes : Fin N → Finset (Fin J))
    (r t : Finset (Fin M)) (hrt : Disjoint r t) (Q : ℕ) (h ξ : ℝ)
    (ζ : ℕ → ℝ) (k : ℕ → ℤ) (θ : ℝ)
    (baseline : (g : Fin M) → P (reindex.symm g).val → ℝ) (ρ : ℝ)
    (hPs : ∀ (a : ↥groupsᶜ) p, p ∈ P a.val → Nat.Prime p)
    (hPb : ∀ (g : Fin M) p, p ∈ P (reindex.symm g).val → Nat.Prime p)
    (hdis : ∀ (a : ↥groupsᶜ) (g : Fin M), Disjoint (P a.val) (P (reindex.symm g).val))
    [∀ g (p : P (reindex.symm g).val), NeZero p.val]
    (retention : Fin (n + 2) → ℝ)
    (code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B))
    (encode : ((g : Fin M) × P (reindex.symm g).val) → ℤ)
    (ν : (Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))) ×
      Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
        ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))))) → ℝ),
    let f := physicalReindexedBigEmbedding (fun g => g ∈ groupsᶜ) reindex
    let patterns := (univ : Finset (RepeatedBigPrimePatternIndex (ell := ell)
      probes (r.map f) (t.map f)))
    let C := repeatedBigPrimePatternCut (ell := ell) probes (r.map f) (t.map f)
    let ζroot := fun time (_ : RepeatedBigPrimePatternIndex (ell := ell)
      probes (r.map f) (t.map f)) => ζ time
    let kroot := fun time (_ : RepeatedBigPrimePatternIndex (ell := ell)
      probes (r.map f) (t.map f)) => k time
    let β := fun (g : Fin M) (p : P (reindex.symm g).val) =>
      ((p.val : ℝ)*baseline g p)⁻¹
    let hC : ∀ i : patterns, ∀ a : ↥groupsᶜ, C i.val a.val = ∅ :=
      fun i a => physical_root_prime_full_pattern_small_cut groups reindex probes r t i.val a
    let K := fun (time : ℕ)
      (i : RepeatedBigPrimePatternIndex (ell := ell) probes (r.map f) (t.map f))
      (L R : PhysicalMarkLists P J ell) (aux : PhysicalAuxLabels P (C i)) =>
      if time % 2 = 0 then
        (starRingEnd ℂ) (physicalRootPrimeKernel P V probes (r.map f) (t.map f)
          ((Finset.disjoint_map f).mpr hrt) Q h ξ i R L aux)
      else physicalRootPrimeKernel P V probes (r.map f) (t.map f)
        ((Finset.disjoint_map f).mpr hrt) Q h ξ i L R aux
    let row := physicalRootFourierRow groups reindex patterns C hC kroot V q ζroot K θ β retention ρ
      hPs hPb hdis code encode ν
    ∀ (m : ℕ), (∀ g : Fin M, (probes (reindex.symm g).val).card ≤ m) →
    0 < ξ → (∀ a : ↥groupsᶜ, vs ≤ V a.val) →
    (∀ g : Fin M, ∑ p ∈ P (reindex.symm g).val, 1 / (p : ℝ) = V (reindex.symm g).val) →
    (∀ g p, 1 / 2 ≤ baseline g p ∧ baseline g p ≤ 1) →
    ∀ (v vmin vmax : ℝ), 0 < ρ → ρ < 1 → 1 < v → 0 < vmin →
    (∀ g : Fin M, vmin ≤ V (reindex.symm g).val) →
    (∀ g : Fin M, V (reindex.symm g).val ≤ vmax) →
    ∀ (j : Fin (n + 1))
      (F : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups reindex → ℂ),
    (∀ s, ProductMemorySymmetric (fun x => F (s,x))) →
    let w := physicalSmallBigMeasure (fun a : ↥groupsᶜ => V a.val)
      (productMemoryWeight (fun g p => β g p / V (reindex.symm g).val)
        (fun g => unrestrictedResidueWeight (fun p => β g p / V (reindex.symm g).val)))
    cleanActiveNorm w (row none (row (some (.inr j)) (row none F))) ≤
      repeatedBigFamilyEnvelope M m Q ξ * A ^ groupsᶜ.card *
        Real.sqrt (unrestrictedEdgeEnergyBound ρ v vmin vmax (ell + m) ^ M) *
          cleanActiveNorm w F := by
  obtain ⟨A, hA, hbound⟩ :=
    exists_physical_mixed_signed_prime_pattern_projected_norm_bound hq0 hq1 hvs ell
  refine ⟨A, hA, ?_⟩
  intro N M J n B P _ groups reindex _ V probes r t hrt Q h ξ ζ k θ baseline ρ hPs hPb hdis _
    retention code encode ν f patterns C ζroot kroot β hC K row
    m hprobes hξ hVs hmass hbaseline v vmin vmax hρ0 hρ1 hv hvmin hVlo hVhi j F hF w
  let decoration := physicalRootMixedFourierMultiplier groups reindex patterns C kroot
    code encode ν hPs hPb hdis
  have hrow := physical_root_projected_prime_edge_eq_signed_action groups reindex V probes r t
    hrt Q h ξ ζ k θ baseline ρ hPs hPb hdis q retention code encode ν j F
  change row none (row (some (.inr j)) (row none F)) = _ at hrow
  rw [hrow]
  have hμ : (fun (g : Fin M) (p : P (reindex.symm g).val) => β g p / V (reindex.symm g).val) =
      (fun g => tiltedPhysicalBirthLaw (P := fun g : Fin M => P (reindex.symm g).val)
        (fun g => V (reindex.symm g).val) g (baseline g)) := by
    funext g p
    exact physical_root_tilted_birth_law (fun g => V (reindex.symm g).val) baseline g p
  dsimp only [w]
  have hμpoint (g : Fin M) (p : P (reindex.symm g).val) :
      β g p / V (reindex.symm g).val =
        tiltedPhysicalBirthLaw (P := fun g : Fin M => P (reindex.symm g).val)
          (fun g => V (reindex.symm g).val) g (baseline g) p :=
    congrFun (congrFun hμ g) p
  simp_rw [hμpoint]
  have hb := hbound ↥groupsᶜ (Fin M) (fun a : ↥groupsᶜ => P a.val)
    (fun g => P (reindex.symm g).val) J B m (fun g => V (reindex.symm g).val) baseline ρ
    (fun a : ↥groupsᶜ => V a.val) (fun g => probes (reindex.symm g).val) r t hrt hprobes
    Q h ξ hξ (n-j.val) (k (n-j.val)) (fun _ => ∅) hVs hmass hbaseline
    v vmin vmax hρ0 hρ1 hv hvmin hVlo hVhi
    (fun i a y ev =>
      physicalMixedFullResidualPhase
        (repeatedBigPrimePatternCut (fun g => probes (reindex.symm g).val) r t i)
        (ζ (n-j.val)) θ (k (n-j.val)) cleanMixedSourceGate
        (cleanMixedTargetGate (fun _ => ∅)) a y ev *
      physicalMixedPhaseCutTransport
        (physical_root_prime_full_pattern_cut groups reindex probes r t i) (k (n-j.val))
        (fun a y ev => decoration (some (.inr j)) y
          ⟨physicalRootPrimeFullPatternEquiv groups reindex probes r t i,a,ev⟩) a y ev)
    (by
      intro i a y ev
      apply physical_mixed_concrete_residual_mul_norm_le
      rw [physical_mixed_phase_cut_transport_apply_reverse]
      exact physical_root_fourier_multiplier_norm_le groups reindex patterns C kroot
        code encode ν hPs hPb hdis _ _ _) F hF
  simpa only [Fintype.card_fin, Fintype.card_coe] using hb
end Bounty
end
end
section
open Finset Filter
open scoped Classical Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
structure CandidateMixedPoolRealization {S G : Type}
    (scale L : ℝ) (Ps : S → Finset ℕ) (P : G → Finset ℕ) where
  smallIndex : S ↪ CandidateSmallGroup scale L
  bigIndex : G → CandidateBigGroup scale L
  smallPool_eq : ∀ s, Ps s = candidateSmallPool scale L (smallIndex s)
  bigPool_eq : ∀ g, P g = candidatePBand (scale * L) (bigIndex g).val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_realized_candidate_omission_arithmetic
    {scale : ℝ} (hscale : 0 < scale) (ell : ℕ) (C₂ : ℝ) :
    ∀ᶠ L : ℝ in atTop, ∀ (S G : Type) [Fintype S]
      (Ps : S → Finset ℕ) (P : G → Finset ℕ)
      (_R : CandidateMixedPoolRealization scale L Ps P),
      (∀ s p, p ∈ Ps s → p.Prime) ∧
      Pairwise (fun s t => Disjoint (Ps s) (Ps t)) ∧
      ∀ (J : ℕ) (labels : PhysicalMarkLists Ps J ell) (g : G) (p : P g),
        p.val.Prime ∧ ∀ k : ℤ, k ≠ 0 → (k.natAbs : ℝ) ≤ L ^ C₂ →
        ¬ (p.val : ℤ) ∣ k ∧
        ∀ A : PrimeOmissionChoices (physicalGroupMarks labels) ell,
          primeOmissionProduct (physicalGroupMarks labels) ell A < p.val := by
  filter_upwards [eventually_candidate_omission_bounds hscale ell C₂,
    eventually_gt_atTop (0 : ℝ)] with L hL hpos
  intro S G _ Ps P R
  have hsmall (s : S) : (R.smallIndex s).val ∈ candidateSmallPIndices scale L :=
    (R.smallIndex s).property
  have hbig (g : G) : (R.bigIndex g).val ∈ candidateBigPIndices scale L :=
    (R.bigIndex g).property
  have hcard : Fintype.card S ≤ (candidateSmallPIndices scale L).card := by
    simpa only [CandidateSmallGroup, Fintype.card_coe] using
      Fintype.card_le_of_injective R.smallIndex R.smallIndex.injective
  refine ⟨?_, ?_, ?_⟩
  · intro s p hp
    rw [R.smallPool_eq s] at hp
    exact hL.2.2.2.2.1 _ (mem_union_left _ (hsmall s)) p hp
  · intro s t hst
    rw [R.smallPool_eq s, R.smallPool_eq t]
    exact hL.2.2.2.2.2 (fun he => hst (R.smallIndex.injective (Subtype.ext he)))
  · intro J labels g p
    have hp : p.val ∈ candidatePBand (scale * L) (R.bigIndex g).val := by
      rw [← R.bigPool_eq g]
      exact p.property
    have hbp := hL.2.2.2.1 _ (hbig g) p.val hp
    refine ⟨hbp.1, ?_⟩
    intro k hk hkb
    refine ⟨physical_pending_step_not_dvd_of_bounds (Int.natAbs_pos.mpr hk)
      (hkb.trans_lt hL.2.1) hbp.2.le, ?_⟩
    intro A
    have hb := prime_omission_product_real_le_pow (physicalGroupMarks labels) ell
      (fun s q hq => hL.2.2.1 _ (hsmall s) q (by
        change q ∈ candidateSmallPool scale L (R.smallIndex s)
        rw [← R.smallPool_eq s]
        exact physical_group_marks_subset labels s hq)) A
    have hpw : (Real.exp (L ^ (1/5 : ℝ))) ^ (ell * Fintype.card S) ≤
        (Real.exp (L ^ (1/5 : ℝ))) ^ (ell * (candidateSmallPIndices scale L).card) :=
      pow_le_pow_right₀ (Real.one_le_exp (Real.rpow_nonneg hpos.le _))
        (Nat.mul_le_mul_left ell hcard)
    exact_mod_cast ((hb.trans hpw).trans_lt hL.1).trans hbp.2
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem uniform_indicator_probability_le_of_fraction {T : Type*}
    (fa fb : Fintype T) (pred : T → Prop) (d₁ d₂ : DecidablePred pred)
    {b : ℝ}
    (h : ((@Finset.filter T pred d₁ (@Finset.univ T fa)).card : ℝ) /
      (@Fintype.card T fa : ℝ) ≤ b) :
    (∑ x ∈ @Finset.univ T fb,
      @ite ℝ (pred x) (d₂ x) (1 / (@Fintype.card T fb : ℝ)) 0) ≤ b := by
  cases Subsingleton.elim fb fa
  cases Subsingleton.elim d₁ (fun x => Classical.propDecidable (pred x))
  cases Subsingleton.elim d₂ (fun x => Classical.propDecidable (pred x))
  exact (le_of_eq (@uniform_indicator_probability_eq T fa pred)).trans h
end Bounty
end
section
open Finset Filter
open scoped Classical Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_realized_candidate_mixed_eligibility_probability_le
    {scale : ℝ} (hscale : 0 < scale) (ell : ℕ) (C₂ : ℝ) :
    ∀ᶠ L : ℝ in atTop,
      ∀ (S G : Type) [Fintype S] [DecidableEq S] [Fintype G] [DecidableEq G]
        (Ps : S → Finset ℕ) (P : G → Finset ℕ)
        (_R : CandidateMixedPoolRealization scale L Ps P) (J B : ℕ)
        (M : G → ℕ) (shared : ∀ g, Finset (Fin (M g)))
        (D_B : SharedActiveLabels (fun g => ↥(P g)) shared → ℕ)
        (k : ℤ), k ≠ 0 → (k.natAbs : ℝ) ≤ L ^ C₂ →
      ∀ s : PhysicalSmallBigState Ps J ell
        (ProductBoundedOrderedState (fun g => ↥(P g))
          (fun g => UnrestrictedResidueParticle (fun p : P g => p.val)) M B),
      productTotalMemory s.2 ≤ B →
      (∑ σ : PhysicalPermutations S J ell,
        if physicalSmallBigEligible (fun g (p : P g) => p.val) shared B
          (fun d c _ => -(k * (D_B c * physicalSharedProduct d : ℕ)))
          (fun d c _ => (D_B c * physicalSharedProduct d : ℕ))
          (physicalSmallBigPermutation σ s)
        then 1 / (Fintype.card (PhysicalPermutations S J ell) : ℝ)
        else 0) ≤ (B : ℝ) / (((J + ell).choose ell) ^ Fintype.card S : ℕ) := by
  filter_upwards [eventually_realized_candidate_omission_arithmetic hscale ell C₂]
    with L hL
  intro S G _ dS _ _ Ps P R J B M shared D_B k hk hkb s hB
  cases Subsingleton.elim dS (Classical.decEq S)
  obtain ⟨hPs, hdis, harith⟩ := hL S G Ps P R
  simp only [physical_small_big_eligible_permute_iff]
  let pred := fun σ : PhysicalPermutations S J ell =>
    ∃ g, (unrestrictedResidueEligible (fun p : P g => p.val)
      (-(k * (smallSourcePermutationDilation s.1.2
        (D_B (productActiveMemorySplit shared B s.2).1) σ : ℤ)))
      (smallSourcePermutationDilation s.1.2
        (D_B (productActiveMemorySplit shared B s.2).1) σ) (s.2 g).2.2).Nonempty
  have h := small_source_pending_eligible_fraction_le s.1.2 hPs hdis
    (fun g (p : P g) => p.val) s.2
    (D_B (productActiveMemorySplit shared B s.2).1) k
    (fun g j => (harith J s.1.2 g ((s.2 g).2.2 j).1).1)
    (fun g j => ((harith J s.1.2 g ((s.2 g).2.2 j).1).2 k hk hkb).1)
    (fun g j => ((harith J s.1.2 g ((s.2 g).2.2 j).1).2 k hk hkb).2)
  change (∑ σ : PhysicalPermutations S J ell,
    if pred σ then (1 : ℝ) / Fintype.card (PhysicalPermutations S J ell) else 0) ≤ _
  exact uniform_indicator_probability_le_of_fraction _ _ pred _ _
    (h.trans (div_le_div_of_nonneg_right (Nat.cast_le.mpr hB) (Nat.cast_nonneg _)))
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_realized_candidate_mixed_reverse_eligibility_probability_le
    {scale : ℝ} (hscale : 0 < scale) (ell : ℕ) (C₂ : ℝ) :
    ∀ᶠ L : ℝ in atTop,
      ∀ (S G : Type) [Fintype S] [DecidableEq S] [Fintype G] [DecidableEq G]
        (Ps : S → Finset ℕ) (P : G → Finset ℕ)
        (_R : CandidateMixedPoolRealization scale L Ps P) (J B : ℕ)
        (M : G → ℕ) (shared : ∀ g, Finset (Fin (M g)))
        (D_B : SharedActiveLabels (fun g => ↥(P g)) shared → ℕ)
        (k : ℤ), k ≠ 0 → (k.natAbs : ℝ) ≤ L ^ C₂ →
      ∀ s : PhysicalSmallBigState Ps J ell
        (ProductBoundedOrderedState (fun g => ↥(P g))
          (fun g => UnrestrictedResidueParticle (fun p : P g => p.val)) M B),
      productTotalMemory s.2 ≤ B →
      (∑ σ : PhysicalPermutations S J ell,
        if physicalSmallBigEligible (fun g (p : P g) => p.val) shared B
          (fun d c _ => -(-(k * (D_B c * physicalSharedProduct d : ℕ))))
          (fun d c _ => (D_B c * physicalSharedProduct d : ℕ))
          (physicalSmallBigPermutation σ s)
        then 1 / (Fintype.card (PhysicalPermutations S J ell) : ℝ)
        else 0) ≤ (B : ℝ) / (((J + ell).choose ell) ^ Fintype.card S : ℕ) := by
  filter_upwards [eventually_realized_candidate_mixed_eligibility_probability_le hscale ell C₂]
    with L hL
  intro S G _ _ _ _ Ps P R J B M shared D_B k hk hkb s hB
  have he : (fun (d : PhysicalSharedLists Ps J)
      (c : SharedActiveLabels (fun g => ↥(P g)) shared) (_ : G) =>
      -(-(k * (D_B c * physicalSharedProduct d : ℕ)))) =
      (fun d c _ => -((-k) * (D_B c * physicalSharedProduct d : ℕ))) := by
    funext d c g
    ring
  rw [he]
  exact hL S G Ps P R J B M shared D_B (-k) (neg_ne_zero.mpr hk)
    (by simpa only [Int.natAbs_neg] using hkb) s hB
end Bounty
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem physical_small_big_average_cap_eq
    {S X : Type*} [Fintype S] [DecidableEq S]
    {Ps : S → Finset ℕ} {J ell : ℕ}
    (f : PhysicalSmallBigState Ps J ell X → ℂ) (cap : X → Prop)
    (dCap : DecidablePred cap)
    (hf : ∀ s, f s = @ite ℂ (cap s.2) (dCap s.2) (f s) 0) :
    physicalSmallBigAverage f = fun s =>
      ∑ σ : PhysicalPermutations S J ell,
        ((1 / (Fintype.card (PhysicalPermutations S J ell) : ℝ) : ℝ) : ℂ) *
          (@ite ℂ (cap s.2) (dCap s.2) (f (physicalSmallBigPermutation σ s)) 0) := by
  funext s
  rw [physical_small_big_average_uniform (inferInstance)]
  apply sum_congr rfl
  intro σ _
  apply congrArg (fun z : ℂ =>
    ((1 / (Fintype.card (PhysicalPermutations S J ell) : ℝ) : ℝ) : ℂ) * z)
  exact hf (physicalSmallBigPermutation σ s)
end Bounty
end
section
open Finset Filter
open scoped Classical Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem exists_physical_small_big_uniform_promotion_energy_bound
    {q vs : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hvs : 0 < vs) (ell : ℕ) :
    ∃ A : ℝ, 1 ≤ A ∧
      ∀ (S G : Type) [Fintype S] [DecidableEq S] [Fintype G] [DecidableEq G]
        (Ps : S → Finset ℕ) [∀ p : PhysicalPrime Ps, NeZero p.2.val]
        (P : G → Finset ℕ) [∀ g (p : P g), NeZero p.val],
      ∀ J B : ℕ,
      ∀ M : G → ℕ,
      ∀ shared : ∀ g, Finset (Fin (M g)),
      ∀ D_B : SharedActiveLabels ((fun g => ↥(P g))) shared → ℕ,
      ∀ k : ℤ,
      ∀ Vs : S → ℝ, (∀ g, vs ≤ Vs g) →
      ∀ μ : ∀ g, (fun g => ↥(P g)) g → ℝ, ∀ ρ : ℝ,
      ∀ V : G → ℝ,
      ∀ v vmin vmax : ℝ, 0 < ρ → ρ < 1 → 1 < v → 0 < vmin →
      (∀ g, vmin ≤ V g) → (∀ g, V g ≤ vmax) →
      (∀ g p, 0 ≤ μ g p) → (∀ g, ∑ p, μ g p ≤ 2) →
      ∀ T : ℕ, (∀ g, (shared g)ᶜ.card ≤ T) →
      ∀ Φ : ∀ s : PhysicalSmallBigState (Ps) J ell
        (ProductBoundedOrderedState ((fun g => ↥(P g)))
          (fun g => UnrestrictedResidueParticle ((fun g (p : P g) => p.val) g)) M B),
        PhysicalSmallBigEvent (PhysicalSmallBigFullEvent ((fun g (p : P g) => p.val)) shared B
          (fun d c _ => -(k * (D_B c * physicalSharedProduct d : ℕ)))
          (fun d c _ => (D_B c * physicalSharedProduct d : ℕ))) s → ℂ,
      ∀ H : ℝ, 0 ≤ H → (∀ s e, ‖Φ s e‖ ≤ H) →
      ∀ δ : ℝ, 0 ≤ δ →
      (∀ s : PhysicalSmallBigState Ps J ell
        (ProductBoundedOrderedState (fun g => ↥(P g))
          (fun g => UnrestrictedResidueParticle (fun p : P g => p.val)) M B),
        productTotalMemory s.2 ≤ B →
        (∑ σ : PhysicalPermutations S J ell,
          if physicalSmallBigEligible (fun g (p : P g) => p.val) shared B
            (fun d c _ => -(k * (D_B c * physicalSharedProduct d : ℕ)))
            (fun d c _ => (D_B c * physicalSharedProduct d : ℕ))
            (physicalSmallBigPermutation σ s)
          then 1 / (Fintype.card (PhysicalPermutations S J ell) : ℝ) else 0) ≤ δ) →
      ∀ F : PhysicalSmallBigState (Ps) J ell
        (ProductBoundedOrderedState ((fun g => ↥(P g)))
          (fun g => UnrestrictedResidueParticle ((fun g (p : P g) => p.val) g)) M B) → ℂ,
      (∀ s, ProductMemorySymmetric (fun x => F (s, x))) →
      physicalSmallBigEnergy Vs (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
        (physicalSmallBigAverage (fun s =>
          physicalSmallBigFullPhasedAction ((fun g (p : P g) => p.val)) shared B
            (fun d c _ => -(k * (D_B c * physicalSharedProduct d : ℕ)))
            (fun d c _ => (D_B c * physicalSharedProduct d : ℕ)) μ ρ V
            (fun c => k * D_B c) Vs q
            (fun y e => if ∃ g, (e.2.2 g).2.1.Nonempty then Φ y e else 0) F s)) ≤
      δ *
        (H ^ 2 * (A ^ (2 * (Fintype.card S)) *
          unrestrictedEdgeEnergyBound ρ v vmin vmax T ^ (Fintype.card G))) *
        physicalSmallBigEnergy Vs (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g))) F := by
  obtain ⟨A, hA, hbound⟩ := exists_physical_small_big_promotion_average_energy_bound hq0 hq1 hvs ell
  refine ⟨A, hA, ?_⟩
  intro S G _ _ _ _ Ps _ P _ J B M shared D_B k Vs hVs μ ρ V v vmin vmax hρ0 hρ1 hv hvmin hVlo hVhi
    hμ hmass T ht Φ H hH hΦ δ hδ hrare F hF
  let aux : PhysicalAuxLabels (Ps) (fun _ => (∅ : Finset (Fin J))) :=
    fun _ j => False.elim ((Finset.notMem_empty j.val) j.property)
  let π : PhysicalPermutations (S) J ell → ℝ :=
    fun _ => 1 / (Fintype.card (PhysicalPermutations (S) J ell) : ℝ)
  have hπ : ∀ σ, 0 ≤ π σ := fun _ => one_div_nonneg.mpr (Nat.cast_nonneg _)
  have hπmass : ∑ σ, π σ ≤ 1 := by
    simp only [π, sum_const, card_univ, nsmul_eq_mul, mul_one_div]
    exact div_self_le_one _
  have h := hbound (S) (G)
    (PhysicalPermutations (S) J ell)
    (Ps) ((fun g => ↥(P g))) ((fun g (p : P g) => p.val))
    J M shared B
    (fun _ d c _ => -(k * (D_B c * physicalSharedProduct d : ℕ)))
    (fun _ d c _ => (D_B c * physicalSharedProduct d : ℕ)) μ ρ V (fun _ c => k * D_B c)
    Vs hVs aux v vmin vmax hρ0 hρ1 hv hvmin hVlo hVhi hμ hmass T ht π hπ hπmass
    (fun σ => σ) (fun s => productTotalMemory s.2 ≤ B) (fun _ => Φ) H hH (fun _ => hΦ)
    δ hδ hrare F hF
  have he := physical_small_big_average_cap_eq (S := S) (Ps := Ps) (J := J) (ell := ell)
    (fun s => physicalSmallBigFullPhasedAction (fun g (p : P g) => p.val) shared B
      (fun d c _ => -(k * (D_B c * physicalSharedProduct d : ℕ)))
      (fun d c _ => (D_B c * physicalSharedProduct d : ℕ)) μ ρ V (fun c => k * D_B c) Vs q
      (fun y e => if ∃ g, (e.2.2 g).2.1.Nonempty then Φ y e else 0) F s)
    (fun x => productTotalMemory x ≤ B)
    (fun x => Classical.propDecidable (productTotalMemory x ≤ B))
    (by
      intro s
      by_cases hs : productTotalMemory s.2 ≤ B
      · simp only [hs, if_true]
      · simp only [hs, if_false]
        exact physical_small_big_full_phased_zero_above_cap (fun g (p : P g) => p.val) shared B
          _ _ μ ρ V (fun c => k * D_B c) Vs q _ F s hs)
  dsimp only [π] at h
  exact (le_of_eq (congrArg
    (physicalSmallBigEnergy Vs (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g))))
    he)).trans h
end Bounty
end
section
open Finset Filter
open scoped Classical Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_realized_candidate_mixed_promotion_energy_le
    {q vs scale : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hvs : 0 < vs) (hscale : 0 < scale)
    (ell : ℕ) (C₂ : ℝ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (S G : Type) [Fintype S] [DecidableEq S] [Fintype G] [DecidableEq G]
        (Ps : S → Finset ℕ) [∀ p : PhysicalPrime Ps, NeZero p.2.val]
        (P : G → Finset ℕ) [∀ g (p : P g), NeZero p.val]
        (_R : CandidateMixedPoolRealization scale L Ps P),
      ∀ J B : ℕ,
      ∀ M : G → ℕ,
      ∀ shared : ∀ g, Finset (Fin (M g)),
      ∀ D_B : SharedActiveLabels ((fun g => ↥(P g))) shared → ℕ,
      ∀ k : ℤ, k ≠ 0 → (k.natAbs : ℝ) ≤ L ^ C₂ →
      ∀ Vs : S → ℝ, (∀ g, vs ≤ Vs g) →
      ∀ μ : ∀ g, (fun g => ↥(P g)) g → ℝ, ∀ ρ : ℝ,
      ∀ V : G → ℝ,
      ∀ v vmin vmax : ℝ, 0 < ρ → ρ < 1 → 1 < v → 0 < vmin →
      (∀ g, vmin ≤ V g) → (∀ g, V g ≤ vmax) →
      (∀ g p, 0 ≤ μ g p) → (∀ g, ∑ p, μ g p ≤ 2) →
      ∀ T : ℕ, (∀ g, (shared g)ᶜ.card ≤ T) →
      ∀ Φ : ∀ s : PhysicalSmallBigState (Ps) J ell
        (ProductBoundedOrderedState ((fun g => ↥(P g)))
          (fun g => UnrestrictedResidueParticle ((fun g (p : P g) => p.val) g)) M B),
        PhysicalSmallBigEvent (PhysicalSmallBigFullEvent ((fun g (p : P g) => p.val)) shared B
          (fun d c _ => -(k * (D_B c * physicalSharedProduct d : ℕ)))
          (fun d c _ => (D_B c * physicalSharedProduct d : ℕ))) s → ℂ,
      ∀ H : ℝ, 0 ≤ H → (∀ s e, ‖Φ s e‖ ≤ H) →
      ∀ F : PhysicalSmallBigState (Ps) J ell
        (ProductBoundedOrderedState ((fun g => ↥(P g)))
          (fun g => UnrestrictedResidueParticle ((fun g (p : P g) => p.val) g)) M B) → ℂ,
      (∀ s, ProductMemorySymmetric (fun x => F (s, x))) →
      physicalSmallBigEnergy Vs (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
        (physicalSmallBigAverage (fun s =>
          physicalSmallBigFullPhasedAction ((fun g (p : P g) => p.val)) shared B
            (fun d c _ => -(k * (D_B c * physicalSharedProduct d : ℕ)))
            (fun d c _ => (D_B c * physicalSharedProduct d : ℕ)) μ ρ V
            (fun c => k * D_B c) Vs q
            (fun y e => if ∃ g, (e.2.2 g).2.1.Nonempty then Φ y e else 0) F s)) ≤
      ((B : ℝ) / (((J + ell).choose ell) ^ (Fintype.card S) : ℕ)) *
        (H ^ 2 * (A ^ (2 * (Fintype.card S)) *
          unrestrictedEdgeEnergyBound ρ v vmin vmax T ^ (Fintype.card G))) *
        physicalSmallBigEnergy Vs (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g))) F := by
  obtain ⟨A, hA, hbound⟩ := exists_physical_small_big_uniform_promotion_energy_bound hq0 hq1 hvs ell
  refine ⟨A, hA, ?_⟩
  filter_upwards [eventually_realized_candidate_mixed_eligibility_probability_le hscale ell C₂] with L hL
  intro S G _ _ _ _ Ps _ P _ R J B M shared D_B k hk hkbound Vs hVs μ ρ V v vmin vmax
    hρ0 hρ1 hv hvmin hVlo hVhi hμ hmass T ht Φ H hH hΦ F hF
  exact hbound S G Ps P J B M shared D_B k Vs hVs μ ρ V v vmin vmax
    hρ0 hρ1 hv hvmin hVlo hVhi hμ hmass T ht Φ H hH hΦ
    ((B : ℝ) / (((J + ell).choose ell) ^ Fintype.card S : ℕ))
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (hL S G Ps P R J B M shared D_B k hk hkbound) F hF
end Bounty
end
section
open Finset Filter
open scoped Classical Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_realized_candidate_mixed_storage_energy_le
    {q vs scale : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hvs : 0 < vs) (hscale : 0 < scale)
    (ell : ℕ) (C₂ : ℝ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (S G : Type) [Fintype S] [DecidableEq S] [Fintype G] [DecidableEq G]
        (Ps : S → Finset ℕ) [∀ p : PhysicalPrime Ps, NeZero p.2.val]
        (P : G → Finset ℕ) [∀ g (p : P g), NeZero p.val]
        (_R : CandidateMixedPoolRealization scale L Ps P),
      ∀ J B : ℕ,
      ∀ M : G → ℕ,
      ∀ shared : ∀ g, Finset (Fin (M g)),
      ∀ D_B : SharedActiveLabels ((fun g => ↥(P g))) shared → ℕ,
      ∀ k : ℤ, k ≠ 0 → (k.natAbs : ℝ) ≤ L ^ C₂ →
      ∀ Vs : S → ℝ, (∀ g, vs ≤ Vs g) →
      ∀ aux : PhysicalAuxLabels (Ps) (fun _ => (∅ : Finset (Fin J))),
      ∀ μ : ∀ g, (fun g => ↥(P g)) g → ℝ, ∀ ρ : ℝ,
      ∀ V : G → ℝ,
      ∀ v vmin vmax : ℝ, 0 < ρ → ρ < 1 → 1 < v → 0 < vmin →
      (∀ g, vmin ≤ V g) → (∀ g, V g ≤ vmax) →
      (∀ g p, 0 ≤ μ g p) → (∀ g, ∑ p, μ g p ≤ 2) →
      ∀ T : ℕ, (∀ g, (shared g)ᶜ.card ≤ T) →
      ∀ F : PhysicalSmallBigState (Ps) J ell
        (ProductBoundedOrderedState ((fun g => ↥(P g)))
          (fun g => UnrestrictedResidueParticle ((fun g (p : P g) => p.val) g)) M B) → ℂ,
      (∀ s, ProductMemorySymmetric (fun x => F (s, x))) →
      physicalSmallBigEnergy Vs (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
        (physicalSmallBigAverage (physicalSmallBigStorageAction ((fun g (p : P g) => p.val)) shared B
          (fun d c _ => -(k * (D_B c * physicalSharedProduct d : ℕ)))
          (fun d c _ => (D_B c * physicalSharedProduct d : ℕ)) μ ρ V
          (fun c => k * D_B c) Vs q aux (physicalSmallBigAverage F))) ≤
      ((B : ℝ) / (((J + ell).choose ell) ^ (Fintype.card S) : ℕ)) *
        (A ^ (2 * (Fintype.card S)) *
          unrestrictedEdgeEnergyBound ρ v vmin vmax T ^ (Fintype.card G)) *
        physicalSmallBigEnergy Vs (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g))) F := by
  obtain ⟨A, hA, hbound⟩ := exists_physical_small_big_storage_sandwich_energy_bound hq0 hq1 hvs ell
  refine ⟨A, hA, ?_⟩
  filter_upwards [eventually_realized_candidate_mixed_reverse_eligibility_probability_le hscale ell C₂] with L hL
  intro S G _ dS _ dG Ps _ P _ R
  cases Subsingleton.elim dS (Classical.decEq S)
  cases Subsingleton.elim dG (Classical.decEq G)
  intro J B M shared D_B k hk hkbound Vs hVs aux μ ρ V v vmin vmax hρ0 hρ1 hv hvmin
    hVlo hVhi hμ hmass T ht F hF
  have h := hbound (S) (G)
    (Ps) ((fun g => ↥(P g))) ((fun g (p : P g) => p.val))
    J M shared B
    (fun d c _ => -(k * (D_B c * physicalSharedProduct d : ℕ)))
    (fun d c _ => (D_B c * physicalSharedProduct d : ℕ)) μ ρ V (fun c => k * D_B c)
    Vs hVs aux v vmin vmax hρ0 hρ1 hv hvmin hVlo hVhi hμ hmass T ht
    ((B : ℝ) / (((J + ell).choose ell) ^ (Fintype.card S) : ℕ))
    (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (by
      intro s hs
      have hh := hL S G Ps P R J B M shared D_B k hk hkbound s hs
      refine le_trans (le_of_eq ?_) hh
      exact uniform_indicator_probability_fintype_eq _ _ _) F hF
  exact h
end Bounty
end
section
open Finset Filter
open scoped Classical Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_realized_candidate_mixed_dirty_energy_le
    {q vs scale : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hvs : 0 < vs) (hscale : 0 < scale)
    (ell : ℕ) (C₂ : ℝ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (S G : Type) [Fintype S] [DecidableEq S] [Fintype G] [DecidableEq G]
        (Ps : S → Finset ℕ) [∀ p : PhysicalPrime Ps, NeZero p.2.val]
        (P : G → Finset ℕ) [∀ g (p : P g), NeZero p.val]
        (_R : CandidateMixedPoolRealization scale L Ps P),
      ∀ J B : ℕ,
      ∀ M : G → ℕ,
      ∀ shared : ∀ g, Finset (Fin (M g)),
      ∀ D_B : SharedActiveLabels ((fun g => ↥(P g))) shared → ℕ,
      ∀ k : ℤ, k ≠ 0 → (k.natAbs : ℝ) ≤ L ^ C₂ →
      ∀ Vs : S → ℝ, (∀ g, vs ≤ Vs g) →
      ∀ μ : ∀ g, (fun g => ↥(P g)) g → ℝ, ∀ ρ : ℝ,
      ∀ V : G → ℝ,
      ∀ v vmin vmax : ℝ, 0 < ρ → ρ < 1 → 1 < v → 0 < vmin →
      (∀ g, vmin ≤ V g) → (∀ g, V g ≤ vmax) →
      (∀ g p, 0 ≤ μ g p) → (∀ g, ∑ p, μ g p ≤ 2) →
      ∀ T : ℕ, (∀ g, (shared g)ᶜ.card ≤ T) →
      ∀ Φ : ∀ s : PhysicalSmallBigState (Ps) J ell
        (ProductBoundedOrderedState ((fun g => ↥(P g)))
          (fun g => UnrestrictedResidueParticle ((fun g (p : P g) => p.val) g)) M B),
        PhysicalSmallBigEvent (PhysicalSmallBigFullEvent ((fun g (p : P g) => p.val)) shared B
          (fun d c _ => -(k * (D_B c * physicalSharedProduct d : ℕ)))
          (fun d c _ => (D_B c * physicalSharedProduct d : ℕ))) s → ℂ,
      (∀ s e, ‖Φ s e‖ ≤ 1) →
      ∀ F : PhysicalSmallBigState (Ps) J ell
        (ProductBoundedOrderedState ((fun g => ↥(P g)))
          (fun g => UnrestrictedResidueParticle ((fun g (p : P g) => p.val) g)) M B) → ℂ,
      (∀ s, ProductMemorySymmetric (fun x => F (s, x))) →
      physicalSmallBigEnergy Vs (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
        (physicalSmallBigAverage (fun s =>
          physicalSmallBigFullPhasedAction ((fun g (p : P g) => p.val)) shared B
            (fun d c _ => -(k * (D_B c * physicalSharedProduct d : ℕ)))
            (fun d c _ => (D_B c * physicalSharedProduct d : ℕ)) μ ρ V
            (fun c => k * D_B c) Vs q
            (fun y e => if ¬ (∀ g, (e.2.2 g).1 = ∅ ∧ (e.2.2 g).2.1 = ∅) then Φ y e else 0)
            (physicalSmallBigAverage F) s)) ≤
      4 * ((B : ℝ) / (((J + ell).choose ell) ^ (Fintype.card S) : ℕ)) *
        (A ^ (2 * (Fintype.card S)) *
          unrestrictedEdgeEnergyBound ρ v vmin vmax T ^ (Fintype.card G)) *
        physicalSmallBigEnergy Vs (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g))) F := by
  obtain ⟨Ap, hAp, hp⟩ := eventually_realized_candidate_mixed_promotion_energy_le hq0 hq1 hvs hscale ell C₂
  obtain ⟨As, hAs, hs⟩ := eventually_realized_candidate_mixed_storage_energy_le hq0 hq1 hvs hscale ell C₂
  refine ⟨max Ap As, hAp.trans (le_max_left _ _), ?_⟩
  filter_upwards [hp, hs] with L hpL hsL
  intro S G _ _ _ _ Ps _ P _ R J B M shared D_B k hk hkbound Vs hVs μ ρ V v vmin vmax hρ0 hρ1 hv hvmin hVlo hVhi
    hμ hmass T ht Φ hΦ F hF
  let W : ProductBoundedOrderedState ((fun g => ↥(P g)))
      (fun g => UnrestrictedResidueParticle ((fun g (p : P g) => p.val) g)) M B → ℝ :=
    productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g))
  let env := complexNormEnvelope (physicalSmallBigAverage F)
  let δ : ℝ := (B : ℝ) / (((J + ell).choose ell) ^ (Fintype.card S) : ℕ)
  let C : ℝ := unrestrictedEdgeEnergyBound ρ v vmin vmax T ^ (Fintype.card G)
  let K : ℝ := (max Ap As) ^ (2 * (Fintype.card S)) * C
  let aux : PhysicalAuxLabels (Ps) (fun _ => (∅ : Finset (Fin J))) :=
    fun _ j => False.elim ((Finset.notMem_empty j.val) j.property)
  have hVs' : ∀ s, 0 < Vs s := fun s => hvs.trans_le (hVs s)
  have hW : ∀ x, 0 ≤ W x := productMemoryWeight_nonneg μ _ hμ (fun g z => hμ g z.1)
  have hδ : 0 ≤ δ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hC : 0 ≤ C := pow_nonneg (unrestrictedEdgeEnergyBound_nonneg ρ v vmin vmax T) _
  have hmax : 0 ≤ max Ap As := (zero_le_one.trans hAp).trans (le_max_left _ _)
  have henv : ∀ s, ProductMemorySymmetric (fun x => env (s, x)) := by
    intro s x g τ
    exact congrArg (fun z : ℂ => (‖z‖ : ℂ))
      (physical_small_big_average_memory_symmetric F hF s x g τ)
  have henvfix : physicalSmallBigAverage env = env := physical_small_big_average_envelope_fixed F
  have henvE : physicalSmallBigEnergy Vs W env ≤ physicalSmallBigEnergy Vs W F :=
    physical_small_big_average_envelope_energy_le Vs hVs' W hW F
  have henv0 : 0 ≤ physicalSmallBigEnergy Vs W env := by
    rw [← physical_small_big_energy_eq]
    exact sum_nonneg fun s _ => mul_nonneg
      (physical_small_big_measure_nonneg Vs hVs' W hW s) (sq_nonneg _)
  have upgrade (a : ℝ) (ha : 0 ≤ a) (haA : a ≤ max Ap As)
      (out : PhysicalSmallBigState (Ps) J ell
        (ProductBoundedOrderedState ((fun g => ↥(P g)))
          (fun g => UnrestrictedResidueParticle ((fun g (p : P g) => p.val) g)) M B) → ℂ)
      (hout : physicalSmallBigEnergy Vs W out ≤
        δ * (a ^ (2 * (Fintype.card S)) * C) * physicalSmallBigEnergy Vs W env) :
      physicalSmallBigEnergy Vs W out ≤ δ * K * physicalSmallBigEnergy Vs W F := by
    apply hout.trans
    refine mul_le_mul ?_ henvE henv0 ?_
    · exact mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha haA _) hC) hδ
    · exact mul_nonneg hδ (mul_nonneg (pow_nonneg hmax _) hC)
  have hprom := hpL S G Ps P R J B M shared D_B k hk hkbound Vs hVs μ ρ V v vmin vmax
    hρ0 hρ1 hv hvmin hVlo hVhi hμ hmass T ht (fun _ _ => 1) 1 zero_le_one
    (by intros; simp only [norm_one, le_refl]) env henv
  simp only [one_pow, one_mul] at hprom
  have hstore := hsL S G Ps P R J B M shared D_B k hk hkbound Vs hVs aux μ ρ V v vmin vmax
    hρ0 hρ1 hv hvmin hVlo hVhi hμ hmass T ht env henv
  rw [henvfix] at hstore
  exact physical_small_big_dirty_energy_of_components Vs W hVs' hW F _ _ _ δ K
    (physical_small_big_averaged_dirty_domination ((fun g (p : P g) => p.val)) shared B
      (fun d c _ => -(k * (D_B c * physicalSharedProduct d : ℕ)))
      (fun d c _ => (D_B c * physicalSharedProduct d : ℕ)) μ ρ V
      (fun c => k * D_B c) Vs q aux hVs' hμ hρ0.le (fun g => (hvmin.trans_le (hVlo g)).le)
      Φ hΦ (physicalSmallBigAverage F))
    (upgrade Ap (zero_le_one.trans hAp) (le_max_left _ _) _ hprom)
    (upgrade As (zero_le_one.trans hAs) (le_max_right _ _) _ hstore)
end Bounty
end
section
open Finset Filter
open scoped Classical Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_realized_candidate_mixed_auxiliary_dirty_energy_le
    {q vs scale : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hvs : 0 < vs) (hscale : 0 < scale)
    (ell : ℕ) (C₂ : ℝ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (S G : Type) [Fintype S] [DecidableEq S] [Fintype G] [DecidableEq G]
        (Ps : S → Finset ℕ) [∀ p : PhysicalPrime Ps, NeZero p.2.val]
        (P : G → Finset ℕ) [∀ g (p : P g), NeZero p.val]
        (_R : CandidateMixedPoolRealization scale L Ps P),
      ∀ J B : ℕ,
      ∀ M : G → ℕ,
      ∀ shared : ∀ g, Finset (Fin (M g)),
      ∀ (Q : Type) [Fintype Q],
      ∀ π : Q → ℝ, (∀ a, 0 ≤ π a) → (∑ a, π a ≤ 1) →
      ∀ D_B : Q → SharedActiveLabels ((fun g => ↥(P g))) shared → ℕ,
      ∀ k : ℤ, k ≠ 0 → (k.natAbs : ℝ) ≤ L ^ C₂ →
      ∀ Vs : S → ℝ, (∀ g, vs ≤ Vs g) →
      ∀ μ : ∀ g, (fun g => ↥(P g)) g → ℝ, ∀ ρ : ℝ,
      ∀ V : G → ℝ,
      ∀ v vmin vmax : ℝ, 0 < ρ → ρ < 1 → 1 < v → 0 < vmin →
      (∀ g, vmin ≤ V g) → (∀ g, V g ≤ vmax) →
      (∀ g p, 0 ≤ μ g p) → (∀ g, ∑ p, μ g p ≤ 2) →
      ∀ T : ℕ, (∀ g, (shared g)ᶜ.card ≤ T) →
      ∀ Φ : ∀ a : Q, ∀ s : PhysicalSmallBigState (Ps) J ell
        (ProductBoundedOrderedState ((fun g => ↥(P g)))
          (fun g => UnrestrictedResidueParticle ((fun g (p : P g) => p.val) g)) M B),
        PhysicalSmallBigEvent (PhysicalSmallBigFullEvent ((fun g (p : P g) => p.val)) shared B
          (fun d c _ => -(k * (D_B a c * physicalSharedProduct d : ℕ)))
          (fun d c _ => (D_B a c * physicalSharedProduct d : ℕ))) s → ℂ,
      (∀ a s e, ‖Φ a s e‖ ≤ 1) →
      ∀ F : PhysicalSmallBigState (Ps) J ell
        (ProductBoundedOrderedState ((fun g => ↥(P g)))
          (fun g => UnrestrictedResidueParticle ((fun g (p : P g) => p.val) g)) M B) → ℂ,
      (∀ s, ProductMemorySymmetric (fun x => F (s, x))) →
      physicalSmallBigEnergy Vs (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
        (physicalSmallBigAverage (fun s => ∑ a, (π a : ℂ) *
          physicalSmallBigFullPhasedAction ((fun g (p : P g) => p.val)) shared B
            (fun d c _ => -(k * (D_B a c * physicalSharedProduct d : ℕ)))
            (fun d c _ => (D_B a c * physicalSharedProduct d : ℕ)) μ ρ V
            (fun c => k * D_B a c) Vs q
            (fun y e => if ¬ (∀ g, (e.2.2 g).1 = ∅ ∧ (e.2.2 g).2.1 = ∅) then Φ a y e else 0)
            (physicalSmallBigAverage F) s)) ≤
      4 * ((B : ℝ) / (((J + ell).choose ell) ^ (Fintype.card S) : ℕ)) *
        (A ^ (2 * (Fintype.card S)) *
          unrestrictedEdgeEnergyBound ρ v vmin vmax T ^ (Fintype.card G)) *
        physicalSmallBigEnergy Vs (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g))) F := by
  obtain ⟨A, hA, hbound⟩ := eventually_realized_candidate_mixed_dirty_energy_le hq0 hq1 hvs hscale ell C₂
  refine ⟨A, hA, ?_⟩
  filter_upwards [hbound] with L hL
  intro S G _ _ _ _ Ps _ P _ R J B M shared Q _ π hπ hπmass D_B k hk hkbound Vs hVs μ ρ V v vmin vmax
    hρ0 hρ1 hv hvmin hVlo hVhi hμ hmass T ht Φ hΦ F hF
  rw [physical_small_big_average_weighted_sum]
  apply physical_small_big_auxiliary_energy_bound Vs (fun s => hvs.trans_le (hVs s))
    (productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g)))
    (productMemoryWeight_nonneg μ _ hμ (fun g z => hμ g z.1)) π hπ hπmass _ F _
  · exact mul_nonneg (mul_nonneg (by norm_num) (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)))
      (mul_nonneg (pow_nonneg (zero_le_one.trans hA) _)
        (pow_nonneg (unrestrictedEdgeEnergyBound_nonneg ρ v vmin vmax T) _))
  · intro a
    exact hL S G Ps P R J B M shared (D_B a) k hk hkbound Vs hVs μ ρ V v vmin vmax
      hρ0 hρ1 hv hvmin hVlo hVhi hμ hmass T ht (Φ a) (hΦ a) F hF
end Bounty
end
section
open Finset Filter
open scoped Classical Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_realized_candidate_physical_mixed_dirty_energy_le
    {q vs scale : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hvs : 0 < vs) (hscale : 0 < scale)
    (ell : ℕ) (C₂ : ℝ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (S G : Type) [Fintype S] [DecidableEq S] [Fintype G] [DecidableEq G]
        (Ps : S → Finset ℕ) [∀ p : PhysicalPrime Ps, NeZero p.2.val]
        (P : G → Finset ℕ) [∀ g (p : P g), NeZero p.val]
        (_R : CandidateMixedPoolRealization scale L Ps P),
      ∀ J B : ℕ,
      ∀ C : G → Finset (Fin J),
      ∀ k : ℤ, k ≠ 0 → (k.natAbs : ℝ) ≤ L ^ C₂ →
      ∀ Vs : S → ℝ, (∀ g, vs ≤ Vs g) →
      ∀ V : G → ℝ,
      ∀ baseline : ∀ g, (fun g => ↥(P g)) g → ℝ,
      ∀ ρ v vmin vmax : ℝ, 0 < ρ → ρ < 1 → 1 < v → 0 < vmin →
      (∀ g, vmin ≤ V g) → (∀ g, V g ≤ vmax) →
      (∀ g : G, ∑ p ∈ P g, 1 / (p : ℝ) = V g) →
      (∀ g p, 1 / 2 ≤ baseline g p ∧ baseline g p ≤ 1) →
      ∀ T : ℕ, (∀ g, ell + (C g).card ≤ T) →
      ∀ Φ : ∀ a : PhysicalAuxLabels
        (P) C,
        ∀ s : PhysicalSmallBigState (Ps) J ell
          (ProductBoundedOrderedState ((fun g => ↥(P g)))
            (fun g => UnrestrictedResidueParticle ((fun g (p : P g) => p.val) g))
            (fun _ => J + ell) B),
        PhysicalSmallBigEvent (PhysicalSmallBigFullEvent ((fun g (p : P g) => p.val))
          (fun g => physicalFullSharedIndices (ell := ell) (C g)) B
          (fun d c g => physicalMixedEdgeDelta C k d c a g)
          (fun d c g => physicalMixedEdgeD C d c a g)) s → ℂ,
      (∀ a s e, ‖Φ a s e‖ ≤ 1) →
      ∀ F : PhysicalSmallBigState (Ps) J ell
        (ProductBoundedOrderedState ((fun g => ↥(P g)))
          (fun g => UnrestrictedResidueParticle ((fun g (p : P g) => p.val) g))
          (fun _ => J + ell) B) → ℂ,
      (∀ s, ProductMemorySymmetric (fun x => F (s, x))) →
      physicalSmallBigEnergy Vs
        (productMemoryWeight (P := (fun g => ↥(P g)))
          (Z := fun g => UnrestrictedResidueParticle ((fun g (p : P g) => p.val) g))
          (t := fun _ => J + ell) (B := B) (fun g => tiltedPhysicalBirthLaw (P := P) V g (baseline g))
          (fun g => unrestrictedResidueWeight (tiltedPhysicalBirthLaw (P := P) V g (baseline g))))
        (physicalSmallBigAverage (fun s => ∑ a, (physicalAuxMass V C a : ℂ) *
          physicalSmallBigFullPhasedAction ((fun g (p : P g) => p.val))
            (fun g => physicalFullSharedIndices (ell := ell) (C g)) B
            (fun d c g => physicalMixedEdgeDelta C k d c a g)
            (fun d c g => physicalMixedEdgeD C d c a g)
            (fun g => tiltedPhysicalBirthLaw (P := P) V g (baseline g)) ρ V
            (fun c => physicalMixedBigStep C k c a) Vs q
            (fun y e => if ¬ (∀ g, (e.2.2 g).1 = ∅ ∧ (e.2.2 g).2.1 = ∅) then Φ a y e else 0)
            (physicalSmallBigAverage F) s)) ≤
      4 * ((B : ℝ) / (((J + ell).choose ell) ^ (Fintype.card S) : ℕ)) *
        (A ^ (2 * (Fintype.card S)) *
          unrestrictedEdgeEnergyBound ρ v vmin vmax T ^ (Fintype.card G)) *
        physicalSmallBigEnergy Vs
          (productMemoryWeight (P := (fun g => ↥(P g)))
          (Z := fun g => UnrestrictedResidueParticle ((fun g (p : P g) => p.val) g))
          (t := fun _ => J + ell) (B := B) (fun g => tiltedPhysicalBirthLaw (P := P) V g (baseline g))
            (fun g => unrestrictedResidueWeight (tiltedPhysicalBirthLaw (P := P) V g (baseline g)))) F := by
  obtain ⟨A, hA, hbound⟩ :=
    eventually_realized_candidate_mixed_auxiliary_dirty_energy_le hq0 hq1 hvs hscale ell C₂
  refine ⟨A, hA, ?_⟩
  filter_upwards [hbound] with L hL
  intro S G _ _ _ _ Ps _ P _ R J B C k hk hkbound Vs hVs V baseline ρ v vmin vmax hρ0 hρ1 hv hvmin hVlo hVhi hMass hbaseline T ht
  have hV : ∀ g, 0 < V g := fun g => hvmin.trans_le (hVlo g)
  have hμ : ∀ g p, 0 ≤ tiltedPhysicalBirthLaw (P := P) V g (baseline g) p := by
    intro g p
    exact tiltedPhysicalBirthLaw_nonneg (P := P) V g (baseline g) (hV g).le
      (fun p => (by norm_num : (0 : ℝ) ≤ 1 / 2).trans (hbaseline g p).1) p
  have hmass : ∀ g, ∑ p, tiltedPhysicalBirthLaw (P := P) V g (baseline g) p ≤ 2 := fun g =>
    (tiltedPhysicalBirthLaw_sum_bounds (P := P) V g (baseline g) (hV g) (hMass g) (hbaseline g)).2
  have hdelta : physicalMixedEdgeDelta (Ps := Ps)
      (P := P) (ell := ell) C k =
      fun d c a _ => -(k * (physicalFullSharedD C c a * physicalSharedProduct d : ℕ)) := by
    funext d c a g
    exact physical_mixed_edge_delta_big_first C k d c a g
  have hdivisor : physicalMixedEdgeD (Ps := Ps)
      (P := P) (ell := ell) C =
      fun d c a _ => ((physicalFullSharedD C c a * physicalSharedProduct d : ℕ) : ℤ) := by
    funext d c a g
    exact physical_mixed_edge_D_big_first C d c a g
  rw [hdelta, hdivisor]
  simp only [physicalMixedBigStep]
  exact hL S G Ps P R J B (fun _ => J + ell) (fun g => physicalFullSharedIndices (ell := ell) (C g))
    (PhysicalAuxLabels (P) C)
    (physicalAuxMass V C) (physical_aux_mass_nonneg V C (fun g => (hV g).le))
    (physical_aux_mass_sum V C hV hMass).le (fun a c => physicalFullSharedD C c a)
    k hk hkbound Vs hVs (fun g => tiltedPhysicalBirthLaw (P := P) V g (baseline g)) ρ V
    v vmin vmax hρ0 hρ1 hv hvmin hVlo hVhi hμ hmass T
    (fun g => by simpa only [physical_full_unshared_indices_card] using ht g)
end Bounty
end
section
open Finset Filter
open scoped Classical Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_realized_candidate_physical_mixed_dirty_projected_norm_le
    {q vs scale : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hvs : 0 < vs) (hscale : 0 < scale)
    (ell : ℕ) (C₂ : ℝ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (S G : Type) [Fintype S] [DecidableEq S] [Fintype G] [DecidableEq G]
        (Ps : S → Finset ℕ) [∀ p : PhysicalPrime Ps, NeZero p.2.val]
        (P : G → Finset ℕ) [∀ g (p : P g), NeZero p.val]
        (_R : CandidateMixedPoolRealization scale L Ps P),
      ∀ J B : ℕ,
      ∀ (C : G → Finset (Fin J)) (k : ℤ),
      k ≠ 0 → (k.natAbs : ℝ) ≤ L ^ C₂ →
      ∀ Vs : S → ℝ, (∀ g, vs ≤ Vs g) →
      ∀ (V : G → ℝ)
        (baseline : ∀ g, P g → ℝ) (ρ v vmin vmax : ℝ),
      0 < ρ → ρ < 1 → 1 < v → 0 < vmin →
      (∀ g, vmin ≤ V g) → (∀ g, V g ≤ vmax) →
      (∀ g : G, ∑ p ∈ P g, 1 / (p : ℝ) = V g) →
      (∀ g p, 1 / 2 ≤ baseline g p ∧ baseline g p ≤ 1) →
      ∀ T : ℕ, (∀ g, ell + (C g).card ≤ T) →
      ∀ (initial : ∀ g, Finset (P g))
        (Ψ : ∀ a (s : PhysicalSmallBigState Ps J ell
          (CleanFullMemoryState P J ell B)),
          PhysicalMixedCoefficientEvent C k a s → ℂ),
      (∀ a s e, ‖Ψ a s e‖ ≤ 1) →
      ∀ f : PhysicalSmallBigState Ps J ell
        (CleanFullMemoryState P J ell B) → ℂ,
      (∀ s, ProductMemorySymmetric (fun x => f (s,x))) →
      let μ := fun g => tiltedPhysicalBirthLaw
        (P := P) V g (baseline g)
      let W := productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g))
      cleanActiveNorm (physicalSmallBigMeasure Vs W)
        (physicalSmallBigJointAverage (physicalMixedCoefficientAction C k V baseline ρ Vs q initial
          (physicalMixedDirtyPhase C k Ψ) (physicalSmallBigJointAverage f))) ≤
      2 * Real.sqrt ((B : ℝ) / (((J + ell).choose ell) ^ Fintype.card S : ℕ)) *
        A ^ Fintype.card S *
        Real.sqrt (unrestrictedEdgeEnergyBound ρ v vmin vmax T ^ Fintype.card G) *
        cleanActiveNorm (physicalSmallBigMeasure Vs W) f := by
  obtain ⟨A, hA, hbound⟩ := eventually_realized_candidate_physical_mixed_dirty_energy_le hq0 hq1 hvs hscale ell C₂
  refine ⟨A, hA, ?_⟩
  filter_upwards [hbound] with L hL
  intro S G _ dS _ dG Ps _ P _ R
  cases Subsingleton.elim dS (Classical.decEq S)
  cases Subsingleton.elim dG (Classical.decEq G)
  intro J B C k hk hkbound Vs hVs V baseline ρ v vmin vmax hρ0 hρ1 hv hvmin hVlo hVhi
    hMass hbaseline T ht initial Ψ hΨ f hf μ W
  have hVs0 : ∀ g, 0 < Vs g := fun g => hvs.trans_le (hVs g)
  have hV : ∀ g, 0 < V g := fun g => hvmin.trans_le (hVlo g)
  have hμ : ∀ g p, 0 ≤ μ g p := fun g p =>
    tiltedPhysicalBirthLaw_nonneg (P := P) V g (baseline g) (hV g).le
      (fun p => (by norm_num : (0 : ℝ) ≤ 1/2).trans (hbaseline g p).1) p
  let fb := physicalSmallBigBigAverage f
  have hfb : ∀ s, ProductMemorySymmetric (fun x => fb (s,x)) :=
    fun s => fullActiveAverage_symmetric (fun x => f (s,x)) (hf s)
  let Φ := fun a s (e : PhysicalMixedCoefficientEvent C k a s) =>
    if ∀ g i, (e.2.2 g).2.2.2 i ∉ initial g then Ψ a s e else 0
  have hΦ : ∀ a s e, ‖Φ a s e‖ ≤ 1 := by
    intro a s e
    dsimp only [Φ]
    split_ifs
    · exact hΨ a s e
    · simp only [norm_zero, zero_le_one]
  have hc := hL S G Ps P R J B C k hk hkbound Vs hVs V baseline ρ v vmin vmax
    hρ0 hρ1 hv hvmin hVlo hVhi hMass hbaseline T ht Φ hΦ fb hfb
  let u := physicalMixedCoefficientAction C k V baseline ρ Vs q initial
    (physicalMixedDirtyPhase C k Ψ) (physicalSmallBigJointAverage f)
  have he : physicalSmallBigEnergy Vs W (physicalSmallBigAverage u) ≤
      4 * ((B : ℝ) / (((J + ell).choose ell) ^ Fintype.card S : ℕ)) *
        (A ^ (2 * Fintype.card S) *
          unrestrictedEdgeEnergyBound ρ v vmin vmax T ^ Fintype.card G) *
        physicalSmallBigEnergy Vs W fb := by
    dsimp only [u]
    rw [physical_mixed_dirty_coefficient_action_eq]
    exact hc
  have hin : physicalSmallBigEnergy Vs W fb ≤ physicalSmallBigEnergy Vs W f := by
    convert physical_small_big_big_average_energy_le Vs hVs0 μ
      (fun g => unrestrictedResidueWeight (μ g)) hμ (fun g z => hμ g z.1) f using 1
  have hout : physicalSmallBigEnergy Vs W (physicalSmallBigJointAverage u) ≤
      physicalSmallBigEnergy Vs W (physicalSmallBigAverage u) := by
    rw [physical_small_big_joint_average_eq_big_small]
    convert physical_small_big_big_average_energy_le Vs hVs0 μ
      (fun g => unrestrictedResidueWeight (μ g)) hμ (fun g z => hμ g z.1)
      (physicalSmallBigAverage u) using 1
  let δ : ℝ := (B : ℝ) / (((J + ell).choose ell) ^ Fintype.card S : ℕ)
  let K : ℝ := unrestrictedEdgeEnergyBound ρ v vmin vmax T ^ Fintype.card G
  have hδ : 0 ≤ δ := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hK : 0 ≤ K := pow_nonneg (unrestrictedEdgeEnergyBound_nonneg ρ v vmin vmax T) _
  have hcoef : 0 ≤ 4 * δ * (A ^ (2 * Fintype.card S) * K) :=
    mul_nonneg (mul_nonneg (by norm_num) hδ)
      (mul_nonneg (pow_nonneg (zero_le_one.trans hA) _) hK)
  have henergy := hout.trans (he.trans (mul_le_mul_of_nonneg_left hin hcoef))
  have hp : (A ^ Fintype.card S) ^ 2 =
      A ^ (2 * Fintype.card S) := by rw [← pow_mul, Nat.mul_comm]
  have hcoefeq : (2 * Real.sqrt δ * A ^ Fintype.card S) ^ 2 * K =
      4 * δ * (A ^ (2 * Fintype.card S) * K) := by
    rw [mul_pow, mul_pow, hp, Real.sq_sqrt hδ]
    ring
  apply physical_small_big_norm_le_of_energy Vs W
    (2 * Real.sqrt δ * A ^ Fintype.card S) K
    (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _))
      (pow_nonneg (zero_le_one.trans hA) _)) hK f _
  rw [hcoefeq]
  convert henergy using 1
end Bounty
end
section
open Finset Filter
open scoped Classical Topology
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem eventually_realized_candidate_physical_mixed_prime_dirty_norm_le
    {q vs scale : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (hvs : 0 < vs) (hscale : 0 < scale)
    (ell : ℕ) (C₂ : ℝ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ᶠ L : ℝ in atTop,
      ∀ (S G : Type) [Fintype S] [DecidableEq S] [Fintype G] [DecidableEq G]
        (Ps : S → Finset ℕ) [∀ p : PhysicalPrime Ps, NeZero p.2.val]
        (P : G → Finset ℕ) [∀ g (p : P g), NeZero p.val]
        (_R : CandidateMixedPoolRealization scale L Ps P),
      ∀ J B m : ℕ,
      ∀ (probes : G → Finset (Fin J))
        (r t : Finset G) (hrt : Disjoint r t),
      (∀ g, (probes g).card ≤ m) →
      ∀ (Q : ℕ) (h ξ : ℝ), 0 < ξ → ∀ k : ℤ, k ≠ 0 → (k.natAbs : ℝ) ≤ L ^ C₂ →
      ∀ Vs : S → ℝ, (∀ g, vs ≤ Vs g) →
      ∀ (V : G → ℝ)
        (baseline : ∀ g, P g → ℝ) (ρ v vmin vmax : ℝ),
      0 < ρ → ρ < 1 → 1 < v → 0 < vmin →
      (∀ g, vmin ≤ V g) → (∀ g, V g ≤ vmax) →
      (∀ g : G, ∑ p ∈ P g, 1 / (p : ℝ) = V g) →
      (∀ g p, 1 / 2 ≤ baseline g p ∧ baseline g p ≤ 1) →
      ∀ (initial : ∀ g, Finset (P g))
        (φ : ∀ i : RepeatedBigPrimePatternIndex (ell := ell) probes r t,
          ∀ a (s : PhysicalSmallBigState Ps J ell
            (CleanFullMemoryState P J ell B)),
            PhysicalMixedCoefficientEvent (repeatedBigPrimePatternCut probes r t i) k a s → ℂ),
      (∀ i a s e, ‖φ i a s e‖ ≤ 1) →
      ∀ f : PhysicalSmallBigState Ps J ell
        (CleanFullMemoryState P J ell B) → ℂ,
      (∀ s, ProductMemorySymmetric (fun x => f (s,x))) →
      let μ := fun g => tiltedPhysicalBirthLaw
        (P := P) V g (baseline g)
      let W := productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g))
      cleanActiveNorm (physicalSmallBigMeasure Vs W)
        (physicalSmallBigJointAverage (physicalMixedPrimePatternAction V baseline ρ Vs q
          probes r t hrt Q h ξ k initial
          (fun i => physicalMixedDirtyPhase (repeatedBigPrimePatternCut probes r t i) k (φ i))
          (physicalSmallBigJointAverage f))) ≤
      repeatedBigFamilyEnvelope (Fintype.card G) m Q ξ *
        (2 * Real.sqrt ((B : ℝ) / (((J + ell).choose ell) ^ Fintype.card S : ℕ)) *
          A ^ Fintype.card S *
          Real.sqrt (unrestrictedEdgeEnergyBound ρ v vmin vmax (ell + m) ^ Fintype.card G)) *
        cleanActiveNorm (physicalSmallBigMeasure Vs W) f := by
  obtain ⟨A, hA, hbound⟩ := eventually_realized_candidate_physical_mixed_dirty_projected_norm_le
    hq0 hq1 hvs hscale ell C₂
  refine ⟨A, hA, ?_⟩
  filter_upwards [hbound] with L hL
  intro S G _ dS _ dG Ps _ P _ R
  cases Subsingleton.elim dS (Classical.decEq S)
  cases Subsingleton.elim dG (Classical.decEq G)
  intro J B m probes r t hrt hp Q h ξ hξ k hk hkbound Vs hVs V baseline ρ v vmin vmax
    hρ0 hρ1 hv hvmin hVlo hVhi hMass hbaseline initial φ hφ f hf μ W
  have hμ : ∀ g p, 0 ≤ μ g p := fun g p =>
    tiltedPhysicalBirthLaw_nonneg (P := P) V g (baseline g) (hvmin.trans_le (hVlo g)).le
      (fun p => (by norm_num : (0 : ℝ) ≤ 1/2).trans (hbaseline g p).1) p
  have hW : ∀ x, 0 ≤ W x := productMemoryWeight_nonneg μ _ hμ (fun g z => hμ g z.1)
  have hw := physical_small_big_measure_nonneg (P := Ps)
    (J := J) (ell := ell) Vs (fun s => hvs.trans_le (hVs s)) W hW
  let cost := 2 * Real.sqrt ((B : ℝ) / (((J + ell).choose ell) ^ Fintype.card S : ℕ)) *
    A ^ Fintype.card S *
    Real.sqrt (unrestrictedEdgeEnergyBound ρ v vmin vmax (ell + m) ^ Fintype.card G)
  have hcost : 0 ≤ cost := mul_nonneg
    (mul_nonneg (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)) (pow_nonneg (zero_le_one.trans hA) _))
    (Real.sqrt_nonneg _)
  have hfinal := physical_mixed_prime_dirty_norm_of_rows V baseline ρ Vs q probes r t hrt hp
    Q h ξ hξ k initial φ hφ (physicalSmallBigMeasure Vs W) hw cost hcost f
    (fun C hC Ψ hΨ => hL S G Ps P R J B C k hk hkbound Vs hVs V baseline ρ v vmin vmax
      hρ0 hρ1 hv hvmin hVlo hVhi hMass hbaseline (ell+m)
      (fun g => Nat.add_le_add_left (hC g) ell) initial Ψ hΨ f hf)
  exact hfinal
end Bounty
end
section
open Finset Filter
open scoped Classical
namespace Bounty.WeakZeroFree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem actual_exists_realized_candidate_physical_mixed_full_norm_bound
    {qsmall vsmall scale : ℝ} (hq0 : 0 ≤ qsmall) (hq1 : qsmall < 1)
    (hvs : 0 < vsmall) (hscale : 0 < scale) (ell : ℕ) (C₂ : ℝ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀
    (c s z a v D ε E beta tau : ℝ)
    (m J : ℕ)
    (_hc : 0 < c) (_hs : 0 ≤ s) (_hz : 0 ≤ z) (_ha : 0 ≤ a)
    (_hv : 0 < v) (_hD : 0 ≤ D) (_hε : 0 < ε) (_htau : 0 ≤ tau)
    (_hell : 0 < ell) (_hml : ell ≤ m)
    (_hgap : beta * Real.log ((ell : ℝ) ^ ell / (m : ℝ) ^ ell) / 2 ≤ -(E + 2))
    (_hDgap : (m : ℝ) * a * Real.log 3 + E + 2 ≤ D),
    let κ := a * Real.log (primeFiberFactorBound v m)
    let s' := s + ε
    let A₀ := D + 2 * (s' + 1)
    let q := 2 * κ + (s' + 1) + 2 * A₀ + 3
    let w := 4 * q + max z q + A₀ + 2
    let x := (s' + w + 2) + 2 * A₀ + 2
    ∀ᶠ L : ℝ in atTop,
    let Q := ⌊L ^ q⌋₊
    let h := L ^ (-w)
    let ξ := L ^ (-x)
    ∀ (S G : Type) [Fintype S] [DecidableEq S] [Fintype G] [DecidableEq G]
      (Ps : S → Finset ℕ) [∀ p : PhysicalPrime Ps, NeZero p.2.val]
      (P : G → Finset ℕ) [∀ g (p : P g), NeZero p.val]
      (_R : CandidateMixedPoolRealization scale L Ps P),
    ∀ V : G → ℝ,
    Pairwise (fun g h => Disjoint (P g) (P h)) →
    (∀ g p, p ∈ P g → p.Prime ∧ Q < p) →
    (∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g) →
    (∀ g, v ≤ V g) →
    (∀ g p, p ∈ P g → Real.log p ≤ L ^ s) →
    (Fintype.card G : ℝ) ≤ a * Real.log L →
    (∀ g, ∃ a b : ℝ, P g = primeBand a b ∧ Real.exp (L ^ c) ≤ a ∧ 0 ≤ b) →
    ∀ probes : G → Finset (Fin J), (∀ g, (probes g).card = m) →
    ∀ r t : Finset G, ∀ hrt : Disjoint r t,
    beta * Real.log L ≤ (r.card : ℝ) → beta * Real.log L ≤ (t.card : ℝ) →
    ∀ ζ θ : ℝ, |ζ| ≤ L ^ z →
    ∀ initial : ∀ g, Finset (P g), (∀ g, (initial g).card ≤ J + ell) →
    ∀ baseline : ∀ g, P g → ℝ,
    ∀ T Pmin : ℝ, 0 ≤ T → T ≤ L ^ tau → Real.exp (L ^ c) ≤ Pmin →
    (∀ g (p : P g), Pmin ≤ (p.val : ℝ)) →
    (∀ g (p : P g), baseline g p = 1 - T / (p.val : ℝ)) →
    (∀ g p, 1 / 2 ≤ baseline g p ∧ baseline g p ≤ 1) →
    ∀ (B : ℕ) (k : ℤ), k ≠ 0 → (k.natAbs : ℝ) ≤ L ^ C₂ →
    ∀ Vs : S → ℝ, (∀ g, vsmall ≤ Vs g) →
    ∀ ρ u vmax : ℝ, 0 < ρ → ρ < 1 → 1 < u → (∀ g, V g ≤ vmax) →
    ∀ f : PhysicalSmallBigState Ps J ell
      (CleanFullMemoryState P J ell B) → ℂ,
    (∀ d, ProductMemorySymmetric (fun y => f (d,y))) →
    let μ := fun g => tiltedPhysicalBirthLaw V g (baseline g)
    let W := productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g))
    cleanActiveNorm (physicalSmallBigMeasure Vs W)
      (physicalSmallBigJointAverage (physicalMixedPrimePatternAction V baseline ρ Vs qsmall
        probes r t hrt Q h ξ k initial
        (fun i => physicalMixedFullResidualPhase (repeatedBigPrimePatternCut probes r t i)
          ζ θ k cleanMixedSourceGate (cleanMixedTargetGate (fun _ => ∅)))
        (physicalSmallBigJointAverage f))) ≤
      A ^ Fintype.card S *
        (L ^ (-E) + 2 * repeatedBigFamilyEnvelope (Fintype.card G) m Q ξ *
          Real.sqrt ((B : ℝ) / (((J + ell).choose ell) ^ Fintype.card S : ℕ)) *
          Real.sqrt (unrestrictedEdgeEnergyBound ρ u v vmax (ell + m) ^ Fintype.card G)) *
        cleanActiveNorm (physicalSmallBigMeasure Vs W) f := by
  obtain ⟨Ac, hAc, hclean⟩ := Bounty.WeakZeroFree.exists_physical_mixed_clean_prime_joint_norm_bound
    qsmall vsmall ell hq0 hq1 hvs
  obtain ⟨Ad, hAd, hdirty⟩ := eventually_realized_candidate_physical_mixed_prime_dirty_norm_le
    hq0 hq1 hvs hscale ell C₂
  refine ⟨max Ac Ad, hAc.trans (le_max_left _ _), ?_⟩
  intro c s z a v D ε E beta tau m J hc hs hz ha hv hD hε htau hell hml hgap hDgap κ s' A₀ q w x
  filter_upwards [hclean actual_zero_free c s z a v D ε E beta tau m J hc hs hz ha hv hD hε htau
      hell hml hgap hDgap, hdirty, eventually_gt_atTop (0 : ℝ)] with L hcl hdi hL
  intro Q h ξ S G _ dS _ dG Ps _ P _ R
  cases Subsingleton.elim dS (Classical.decEq S)
  cases Subsingleton.elim dG (Classical.decEq G)
  intro V hdisj hP hmass hV hlog hcard hband probes hp r t hrt hr ht ζ θ hζ
    initial hinitial baseline T Pmin hT hTmax hPmin hpmin hb hbaseline B k hk hkbound
    Vs hVs ρ u vmax hρ0 hρ1 hu hVhi f hf μ W
  have hμ : ∀ g p, 0 ≤ μ g p := fun g p => tiltedPhysicalBirthLaw_nonneg V g (baseline g)
    (hv.trans_le (hV g)).le (fun p => (by norm_num : (0 : ℝ) ≤ 1/2).trans (hbaseline g p).1) p
  have hW : ∀ y, 0 ≤ W y := productMemoryWeight_nonneg μ _ hμ (fun g z => hμ g z.1)
  have hVs0 : ∀ g, 0 < Vs g := fun g => hvs.trans_le (hVs g)
  have hξ : 0 < ξ := Real.rpow_pos_of_pos hL _
  have hc0 := hcl P V hdisj hP hmass hV hlog hcard hband probes hp r t hrt hr ht
    ζ θ hζ initial hinitial baseline T Pmin hT hTmax hPmin hpmin hb
    S Ps B k μ ρ hμ hρ0.le hρ1.le
    Vs hVs (fun _ => ∅) f hf
  have hd0 := hdi S G Ps P R J B m probes r t hrt (fun g => (hp g).le) Q h ξ hξ k hk hkbound
    Vs hVs V baseline ρ u v vmax hρ0 hρ1 hu hv hV hVhi hmass hbaseline initial
    (fun i => physicalMixedFullResidualPhase (repeatedBigPrimePatternCut probes r t i)
      ζ θ k cleanMixedSourceGate (cleanMixedTargetGate (fun _ => ∅)))
    (fun i a y e => physical_mixed_concrete_residual_norm_le _ ζ θ k (fun _ => ∅) a y e) f hf
  let C := repeatedBigPrimePatternCut (ell := ell) probes r t
  let kept := fun U : Finset (RepeatedBigFlatIndex G J ell) =>
    primeProductRetainedCells (fun j : U => P j.val.1) (fun j => V j.val.1) h ξ
  let K := repeatedBigPrimePatternKernel P V probes r t hrt Q h kept
  let clean := physicalSmallBigJointAverage (physicalMixedGatedCleanPatternAction initial V baseline C
    ζ θ ρ k (fun i a b c => repeatedBigPrimePatternWeight probes r t i * K i a b c)
    Vs qsmall cleanMixedSourceGate (cleanMixedTargetGate (fun _ => ∅)) (physicalSmallBigJointAverage f))
  let dirty := physicalSmallBigJointAverage (physicalMixedPrimePatternAction V baseline ρ Vs qsmall
    probes r t hrt Q h ξ k initial
    (fun i => physicalMixedDirtyPhase (C i) k
      (physicalMixedFullResidualPhase (C i) ζ θ k cleanMixedSourceGate (cleanMixedTargetGate (fun _ => ∅))))
    (physicalSmallBigJointAverage f))
  let δ := (B : ℝ) / (((J + ell).choose ell) ^ Fintype.card S : ℕ)
  let Ce := unrestrictedEdgeEnergyBound ρ u v vmax (ell + m) ^ Fintype.card G
  let H := repeatedBigFamilyEnvelope (Fintype.card G) m Q ξ
  have hc' : cleanActiveNorm (physicalSmallBigMeasure Vs W) clean ≤
      Ac ^ Fintype.card S * L ^ (-E) * cleanActiveNorm (physicalSmallBigMeasure Vs W) f := by
    convert hc0 using 1
    all_goals rfl
  have hd' : cleanActiveNorm (physicalSmallBigMeasure Vs W) dirty ≤
      H * (2 * Real.sqrt δ * Ad ^ Fintype.card S * Real.sqrt Ce) *
        cleanActiveNorm (physicalSmallBigMeasure Vs W) f := hd0
  have heq := physical_mixed_prime_projected_clean_dirty V baseline ρ Vs qsmall probes r t hrt
    Q h ξ ζ θ k initial cleanMixedSourceGate (cleanMixedTargetGate (fun _ => ∅)) f
  have hsum := physical_small_big_clean_rare_norm_le Vs W hVs0 hW f _ clean dirty heq _ _ hc' hd'
  have hcPow : Ac ^ Fintype.card S ≤ (max Ac Ad) ^ Fintype.card S :=
    pow_le_pow_left₀ (zero_le_one.trans hAc) (le_max_left _ _) _
  have hdPow : Ad ^ Fintype.card S ≤ (max Ac Ad) ^ Fintype.card S :=
    pow_le_pow_left₀ (zero_le_one.trans hAd) (le_max_right _ _) _
  have hH : 0 ≤ H := repeated_big_family_envelope_nonneg _ _ _ _
  have hnorm : 0 ≤ cleanActiveNorm (physicalSmallBigMeasure Vs W) f := Real.sqrt_nonneg _
  refine hsum.trans (mul_le_mul_of_nonneg_right ?_ hnorm)
  calc
    Ac ^ Fintype.card S * L ^ (-E) +
        H * (2 * Real.sqrt δ * Ad ^ Fintype.card S * Real.sqrt Ce) ≤
      (max Ac Ad) ^ Fintype.card S * L ^ (-E) +
        H * (2 * Real.sqrt δ * (max Ac Ad) ^ Fintype.card S * Real.sqrt Ce) :=
      (add_le_add) (mul_le_mul_of_nonneg_right hcPow (Real.rpow_nonneg hL.le _))
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hdPow (mul_nonneg (by norm_num) (Real.sqrt_nonneg _)))
          (Real.sqrt_nonneg _)) hH)
    _ = _ := by ring
end Bounty.WeakZeroFree
end
section
open Finset Filter
open scoped Topology BigOperators Classical
namespace Bounty.WeakZeroFree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem actual_exists_realized_candidate_physical_mixed_signed_full_norm_bound
    {qsmall vsmall scale : ℝ} (hq0 : 0 ≤ qsmall) (hq1 : qsmall < 1)
    (hvs : 0 < vsmall) (hscale : 0 < scale) (ell : ℕ) (C₂ : ℝ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀
    (c s z a v D ε E beta tau : ℝ)
    (m J : ℕ)
    (_hc : 0 < c) (_hs : 0 ≤ s) (_hz : 0 ≤ z) (_ha : 0 ≤ a)
    (_hv : 0 < v) (_hD : 0 ≤ D) (_hε : 0 < ε) (_htau : 0 ≤ tau)
    (_hell : 0 < ell) (_hml : ell ≤ m)
    (_hgap : beta * Real.log ((ell : ℝ) ^ ell / (m : ℝ) ^ ell) / 2 ≤ -(E + 2))
    (_hDgap : (m : ℝ) * a * Real.log 3 + E + 2 ≤ D),
    let κ := a * Real.log (primeFiberFactorBound v m)
    let s' := s + ε
    let A₀ := D + 2 * (s' + 1)
    let q := 2 * κ + (s' + 1) + 2 * A₀ + 3
    let w := 4 * q + max z q + A₀ + 2
    let x := (s' + w + 2) + 2 * A₀ + 2
    ∀ᶠ L : ℝ in atTop,
    let Q := ⌊L ^ q⌋₊
    let h := L ^ (-w)
    let ξ := L ^ (-x)
    ∀ (S G : Type) [Fintype S] [DecidableEq S] [Fintype G] [DecidableEq G]
      (Ps : S → Finset ℕ) [∀ p : PhysicalPrime Ps, NeZero p.2.val]
      (P : G → Finset ℕ) [∀ g (p : P g), NeZero p.val]
      (_R : CandidateMixedPoolRealization scale L Ps P),
    ∀ V : G → ℝ,
    Pairwise (fun g h => Disjoint (P g) (P h)) →
    (∀ g p, p ∈ P g → p.Prime ∧ Q < p) →
    (∀ g, ∑ p ∈ P g, 1 / (p : ℝ) = V g) →
    (∀ g, v ≤ V g) →
    (∀ g p, p ∈ P g → Real.log p ≤ L ^ s) →
    (Fintype.card (G) : ℝ) ≤ a * Real.log L →
    (∀ g, ∃ a b : ℝ, P g = primeBand a b ∧ Real.exp (L ^ c) ≤ a ∧ 0 ≤ b) →
    ∀ probes : G → Finset (Fin J), (∀ g, (probes g).card = m) →
    ∀ r t : Finset (G), ∀ hrt : Disjoint r t,
    beta * Real.log L ≤ (r.card : ℝ) → beta * Real.log L ≤ (t.card : ℝ) →
    ∀ ζ θ : ℝ, |ζ| ≤ L ^ z →
    ∀ initial : ∀ g, Finset (P g), (∀ g, (initial g).card ≤ J + ell) →
    ∀ baseline : ∀ g, P g → ℝ,
    ∀ T Pmin : ℝ, 0 ≤ T → T ≤ L ^ tau → Real.exp (L ^ c) ≤ Pmin →
    (∀ g (p : P g), Pmin ≤ (p.val : ℝ)) →
    (∀ g (p : P g), baseline g p = 1 - T / (p.val : ℝ)) →
    (∀ g p, 1 / 2 ≤ baseline g p ∧ baseline g p ≤ 1) →
    ∀ (B time : ℕ) (k : ℤ), k ≠ 0 → (k.natAbs : ℝ) ≤ L ^ C₂ →
    ∀ Vs : S → ℝ, (∀ g, vsmall ≤ Vs g) →
    ∀ ρ u vmax : ℝ, 0 < ρ → ρ < 1 → 1 < u → (∀ g, V g ≤ vmax) →
    ∀ f : PhysicalSmallBigState (Ps) J ell
      (CleanFullMemoryState P J ell B) → ℂ,
    (∀ d, ProductMemorySymmetric (fun y => f (d,y))) →
    let μ := fun g => tiltedPhysicalBirthLaw V g (baseline g)
    let W := productMemoryWeight μ (fun g => unrestrictedResidueWeight (μ g))
    cleanActiveNorm (physicalSmallBigMeasure Vs W)
      (physicalSmallBigJointAverage (physicalMixedSignedPrimePatternAction V baseline ρ Vs qsmall
        probes r t hrt Q h ξ time k initial
        (fun i => physicalMixedFullResidualPhase (repeatedBigPrimePatternCut probes r t i)
          ζ θ k cleanMixedSourceGate (cleanMixedTargetGate (fun _ => ∅)))
        (physicalSmallBigJointAverage f))) ≤
      A ^ (Fintype.card S) *
        (L ^ (-E) + 2 * repeatedBigFamilyEnvelope (Fintype.card G) m Q ξ *
          Real.sqrt ((B : ℝ) / (((J + ell).choose ell) ^ (Fintype.card S) : ℕ)) *
          Real.sqrt (unrestrictedEdgeEnergyBound ρ u v vmax (ell + m) ^ (Fintype.card G))) *
        cleanActiveNorm (physicalSmallBigMeasure Vs W) f := by
  obtain ⟨A, hA, hbound⟩ :=
    actual_exists_realized_candidate_physical_mixed_full_norm_bound hq0 hq1 hvs hscale ell C₂
  refine ⟨A, hA, ?_⟩
  intro c s z a v D ε E beta tau m J hc hs hz ha hv hD hε htau hell hml hgap hDgap
    κ s' A₀ q w x
  filter_upwards [hbound c s z a v D ε E beta tau m J hc hs hz ha hv hD hε htau
    hell hml hgap hDgap] with L hL
  intro Q h ξ S G _ dS _ dG Ps _ P _ R
  cases Subsingleton.elim dS (Classical.decEq S)
  cases Subsingleton.elim dG (Classical.decEq G)
  intro V hdis hprime hmass hV hlog hcard hband probes hprobes
  have hbase := hL S G Ps P R V hdis hprime hmass hV hlog hcard hband probes hprobes
  intro r t hrt hr ht ζ θ hζ initial hinitial baseline T Pmin hT hTmax hPmin
    hPlow hbaseline hbaselineBounds B time k hk hkmax Vs hVs ρ u vmax hρ0 hρ1 hu hVhi
    f hf μ W
  by_cases htime : time % 2 = 0
  · have hb := hbase t r hrt.symm ht hr (-ζ) (-θ)
      (by simpa only [abs_neg] using hζ) initial hinitial baseline T Pmin
      hT hTmax hPmin hPlow hbaseline hbaselineBounds B k hk hkmax Vs hVs
      ρ u vmax hρ0 hρ1 hu hVhi (fun y => (starRingEnd ℂ) (f y))
      (fun d => product_memory_symmetric_conj (fun y => f (d,y)) (hf d))
    rw [physical_mixed_signed_prime_even_eq_conj_swapped (htime := htime),
      ← physical_small_big_joint_average_conj f,
      physical_small_big_joint_average_conj, clean_active_norm_conj]
    simpa only [clean_active_norm_conj] using hb
  · rw [physical_mixed_signed_prime_pattern_action_of_odd (htime := htime)]
    exact hbase r t hrt hr ht ζ θ hζ initial hinitial baseline T Pmin
      hT hTmax hPmin hPlow hbaseline hbaselineBounds B k hk hkmax Vs hVs
      ρ u vmax hρ0 hρ1 hu hVhi f hf
end Bounty.WeakZeroFree
end
section
open Finset
open scoped Classical
namespace Bounty
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateRootBigGroups {N : ℕ} (scale L : ℝ)
    (E : Fin N ≃ ↥(candidatePIndices scale L)) : Finset (Fin N) :=
  univ.filter (fun i => (E i).val ∈ candidateBigPIndices scale L)
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateRootPools {N : ℕ} (scale L : ℝ)
    (E : Fin N ≃ ↥(candidatePIndices scale L)) : Fin N → Finset ℕ :=
  fun i => candidatePBand (scale * L) (E i).val
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_root_big_groups_mem {N : ℕ} (scale L : ℝ)
    (E : Fin N ≃ ↥(candidatePIndices scale L)) (i : Fin N) :
    i ∈ candidateRootBigGroups scale L E ↔ (E i).val ∈ candidateBigPIndices scale L := by
  simp only [candidateRootBigGroups, mem_filter, mem_univ, true_and]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
noncomputable def candidateRootMixedPoolRealization {N M : ℕ} (scale L : ℝ)
    (E : Fin N ≃ ↥(candidatePIndices scale L))
    (e : {g // g ∉ (candidateRootBigGroups scale L E)ᶜ} ≃ Fin M) :
    CandidateMixedPoolRealization scale L
      (fun a : ↥(candidateRootBigGroups scale L E)ᶜ => candidateRootPools scale L E a.val)
      (fun g : Fin M => candidateRootPools scale L E (e.symm g).val) where
  smallIndex :=
    { toFun := fun a => ⟨(E a.val).val, by
        have hnot : (E a.val).val ∉ candidateBigPIndices scale L := by
          intro h
          exact (mem_compl.mp a.property) ((candidate_root_big_groups_mem scale L E a.val).mpr h)
        have hmem := (E a.val).property
        change (E a.val).val ∈ candidateSmallPIndices scale L ∪ candidateBigPIndices scale L at hmem
        exact (mem_union.mp hmem).resolve_right hnot⟩
      inj' := by
        intro a b hab
        apply Subtype.ext
        apply E.injective
        apply Subtype.ext
        exact congrArg (fun z : CandidateSmallGroup scale L => z.val) hab }
  bigIndex := fun g => ⟨(E (e.symm g).val).val, by
    apply (candidate_root_big_groups_mem scale L E (e.symm g).val).mp
    simpa only [mem_compl, not_not] using (e.symm g).property⟩
  smallPool_eq := fun _ => rfl
  bigPool_eq := fun _ => rfl
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_root_big_groups_card {N : ℕ} (scale L : ℝ)
    (E : Fin N ≃ ↥(candidatePIndices scale L)) :
    (candidateRootBigGroups scale L E).card = (candidateBigPIndices scale L).card := by
  apply card_bij (fun i _ => (E i).val)
  · intro i hi
    exact (candidate_root_big_groups_mem scale L E i).mp hi
  · intro i _ j _ hij
    exact E.injective (Subtype.ext hij)
  · intro j hj
    refine ⟨E.symm ⟨j, mem_union_right _ hj⟩, ?_, ?_⟩
    · apply (candidate_root_big_groups_mem scale L E _).mpr
      simpa only [Equiv.apply_symm_apply] using hj
    · simp only [Equiv.apply_symm_apply]
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem candidate_root_small_groups_card {N : ℕ} (scale L : ℝ)
    (E : Fin N ≃ ↥(candidatePIndices scale L))
    (hdis : Disjoint (candidateSmallPIndices scale L) (candidateBigPIndices scale L)) :
    (candidateRootBigGroups scale L E)ᶜ.card = (candidateSmallPIndices scale L).card := by
  apply card_bij (fun i _ => (E i).val)
  · intro i hi
    have hmem := (E i).property
    change (E i).val ∈ candidateSmallPIndices scale L ∪ candidateBigPIndices scale L at hmem
    apply (mem_union.mp hmem).resolve_right
    intro hb
    exact (mem_compl.mp hi) ((candidate_root_big_groups_mem scale L E i).mpr hb)
  · intro i _ j _ hij
    exact E.injective (Subtype.ext hij)
  · intro j hj
    refine ⟨E.symm ⟨j, mem_union_left _ hj⟩, ?_, ?_⟩
    · apply mem_compl.mpr
      intro hb
      have hb' := (candidate_root_big_groups_mem scale L E _).mp hb
      simp only [Equiv.apply_symm_apply] at hb'
      exact disjoint_left.mp hdis hj hb'
    · simp only [Equiv.apply_symm_apply]
end Bounty
end
section
open Finset Filter
open scoped Topology BigOperators Classical
namespace Bounty.WeakZeroFree
set_option maxRecDepth 8000 in
set_option maxHeartbeats 4000000 in
theorem actual_exists_realized_root_projected_good_norm_bound
    {qsmall vsmall scale : ℝ} (hq0 : 0 ≤ qsmall) (hq1 : qsmall < 1)
    (hvs : 0 < vsmall) (hscale : 0 < scale) (ell : ℕ) (C₂ : ℝ) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀
    (c s z a v D ε E beta tau : ℝ)
    (m J : ℕ)
    (_hc : 0 < c) (_hs : 0 ≤ s) (_hz : 0 ≤ z) (_ha : 0 ≤ a)
    (_hv : 0 < v) (_hD : 0 ≤ D) (_hε : 0 < ε) (_htau : 0 ≤ tau)
    (_hell : 0 < ell) (_hml : ell ≤ m)
    (_hgap : beta * Real.log ((ell : ℝ) ^ ell / (m : ℝ) ^ ell) / 2 ≤ -(E + 2))
    (_hDgap : (m : ℝ) * a * Real.log 3 + E + 2 ≤ D),
    let κ := a * Real.log (primeFiberFactorBound v m)
    let s' := s + ε
    let A₀ := D + 2 * (s' + 1)
    let q := 2 * κ + (s' + 1) + 2 * A₀ + 3
    let w := 4 * q + max z q + A₀ + 2
    let x := (s' + w + 2) + 2 * A₀ + 2
    ∀ᶠ L : ℝ in atTop,
    let Q := ⌊L ^ q⌋₊
    let h := L ^ (-w)
    let ξ := L ^ (-x)
    ∀ {N M n B : ℕ} (P : Fin N → Finset ℕ)
      [∀ z : PhysicalPrime P, NeZero z.2.val]
      (groups : Finset (Fin N)) (reindex : {g // g ∉ groupsᶜ} ≃ Fin M)
      [∀ z : PhysicalPrime (fun a : ↥groupsᶜ => P a.val), NeZero z.2.val]
      [∀ g (p : P (reindex.symm g).val), NeZero p.val]
      (hPs : ∀ (a : ↥groupsᶜ) p, p ∈ P a.val → Nat.Prime p)
      (hPb : ∀ (g : Fin M) p, p ∈ P (reindex.symm g).val → Nat.Prime p)
      (hcross : ∀ (a : ↥groupsᶜ) (g : Fin M), Disjoint (P a.val) (P (reindex.symm g).val))
      (_R : CandidateMixedPoolRealization scale L (fun a : ↥groupsᶜ => P a.val)
        (fun g : Fin M => P (reindex.symm g).val)) (V : Fin N → ℝ),
    Pairwise (fun g h : Fin M => Disjoint (P (reindex.symm g).val) (P (reindex.symm h).val)) →
    (∀ (g : Fin M) p, p ∈ P (reindex.symm g).val → p.Prime ∧ Q < p) →
    (∀ g : Fin M, ∑ p ∈ P (reindex.symm g).val, 1 / (p : ℝ) = V (reindex.symm g).val) →
    (∀ g : Fin M, v ≤ V (reindex.symm g).val) →
    (∀ (g : Fin M) p, p ∈ P (reindex.symm g).val → Real.log p ≤ L ^ s) →
    (M : ℝ) ≤ a * Real.log L →
    (∀ g : Fin M, ∃ a b : ℝ, P (reindex.symm g).val = primeBand a b ∧
      Real.exp (L ^ c) ≤ a ∧ 0 ≤ b) →
    ∀ probes : Fin N → Finset (Fin J), (∀ g : Fin M, (probes (reindex.symm g).val).card = m) →
    ∀ r t : Finset (Fin M), ∀ hrt : Disjoint r t,
    beta * Real.log L ≤ (r.card : ℝ) → beta * Real.log L ≤ (t.card : ℝ) →
    ∀ (ζ : ℕ → ℝ) (k : ℕ → ℤ) (θ : ℝ) (j : Fin (n + 1)),
    |ζ (n-j.val)| ≤ L ^ z → k (n-j.val) ≠ 0 → ((k (n-j.val)).natAbs : ℝ) ≤ L ^ C₂ →
    ∀ baseline : (g : Fin M) → P (reindex.symm g).val → ℝ,
    ∀ T Pmin : ℝ, 0 ≤ T → T ≤ L ^ tau → Real.exp (L ^ c) ≤ Pmin →
    (∀ (g : Fin M) (p : P (reindex.symm g).val), Pmin ≤ (p.val : ℝ)) →
    (∀ (g : Fin M) (p : P (reindex.symm g).val), baseline g p = 1 - T / (p.val : ℝ)) →
    (∀ g p, 1 / 2 ≤ baseline g p ∧ baseline g p ≤ 1) →
    (∀ a : ↥groupsᶜ, vsmall ≤ V a.val) →
    ∀ ρ u vmax : ℝ, 0 < ρ → ρ < 1 → 1 < u → (∀ g : Fin M, V (reindex.symm g).val ≤ vmax) →
    ∀ (retention : Fin (n + 2) → ℝ)
      (code : PhysicalRootCommonForestCode (M := M) (J := J) (ell := ell) (n := n) (B := B))
      (encode : ((g : Fin M) × P (reindex.symm g).val) → ℤ)
      (ν : (Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
          ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1))))) ×
        Fin (Fintype.card (FullMixedCommonBirthAddress (fun _ : Fin M => J + ell) B
          ((List.range (4 * (n + 1) + 1)).map (physicalSelectedFineTag (n + 1)))))) → ℝ),
    j ∉ physicalSelectedAffectedEdges (fun _ : Fin M => J + ell) B (n + 1) code →
    ∀ F : PhysicalRootMixedState (P := P) (J := J) (ell := ell) (B := B) groups reindex → ℂ,
    (∀ d, ProductMemorySymmetric (fun x => F (d,x))) →
    let f := physicalReindexedBigEmbedding (fun g => g ∈ groupsᶜ) reindex
    let patterns := (univ : Finset (RepeatedBigPrimePatternIndex (ell := ell)
      probes (r.map f) (t.map f)))
    let C := repeatedBigPrimePatternCut (ell := ell) probes (r.map f) (t.map f)
    let ζroot := fun time (_ : RepeatedBigPrimePatternIndex (ell := ell)
      probes (r.map f) (t.map f)) => ζ time
    let kroot := fun time (_ : RepeatedBigPrimePatternIndex (ell := ell)
      probes (r.map f) (t.map f)) => k time
    let β := fun (g : Fin M) (p : P (reindex.symm g).val) =>
      ((p.val : ℝ)*baseline g p)⁻¹
    let hC : ∀ i : patterns, ∀ a : ↥groupsᶜ, C i.val a.val = ∅ :=
      fun i a => physical_root_prime_full_pattern_small_cut groups reindex probes r t i.val a
    let K := fun (time : ℕ)
      (i : RepeatedBigPrimePatternIndex (ell := ell) probes (r.map f) (t.map f))
      (L R : PhysicalMarkLists P J ell) (aux : PhysicalAuxLabels P (C i)) =>
      if time % 2 = 0 then
        (starRingEnd ℂ) (physicalRootPrimeKernel P V probes (r.map f) (t.map f)
          ((Finset.disjoint_map f).mpr hrt) Q h ξ i R L aux)
      else physicalRootPrimeKernel P V probes (r.map f) (t.map f)
        ((Finset.disjoint_map f).mpr hrt) Q h ξ i L R aux
    let row := physicalRootFourierRow groups reindex patterns C hC kroot V qsmall ζroot K θ β retention ρ
      hPs hPb hcross code encode ν
    let Wroot := physicalSmallBigMeasure (fun a : ↥groupsᶜ => V a.val)
      (productMemoryWeight (fun g p => β g p / V (reindex.symm g).val)
        (fun g => unrestrictedResidueWeight (fun p => β g p / V (reindex.symm g).val)))
    cleanActiveNorm Wroot (row none (row (some (.inr j)) (row none F))) ≤
      A ^ groupsᶜ.card *
        (L ^ (-E) + 2 * repeatedBigFamilyEnvelope M m Q ξ *
          Real.sqrt ((B : ℝ) / (((J + ell).choose ell) ^ groupsᶜ.card : ℕ)) *
          Real.sqrt (unrestrictedEdgeEnergyBound ρ u v vmax (ell + m) ^ M)) *
        cleanActiveNorm Wroot F := by
  obtain ⟨A, hA, hbound⟩ :=
    actual_exists_realized_candidate_physical_mixed_signed_full_norm_bound
      hq0 hq1 hvs hscale ell C₂
  refine ⟨A, hA, ?_⟩
  intro c s z a v D ε E beta tau m J hc hs hz ha hv hD hε htau hell hml hgap hDgap
    κ s' A₀ q w x
  filter_upwards [hbound c s z a v D ε E beta tau m J hc hs hz ha hv hD hε htau
    hell hml hgap hDgap] with L hL
  intro Q h ξ N M n B P _ groups reindex _ _ hPs hPb hcross R V hbdis hprime hmass hV
    hlog hcard hband probes hprobes r t hrt hr ht ζ k θ j hζ hk hkmax baseline T Pmin
    hT hTmax hPmin hPlow hbaseline hbaselineBounds hVs ρ u vmax hρ0 hρ1 hu hVhi
    retention code encode ν hj F hF f patterns C ζroot kroot β hC K row Wroot
  have hb := hL ↥groupsᶜ (Fin M) (fun a : ↥groupsᶜ => P a.val)
    (fun g => P (reindex.symm g).val) R (fun g => V (reindex.symm g).val)
    hbdis hprime hmass hV hlog (by simpa only [Fintype.card_fin] using hcard) hband
    (fun g => probes (reindex.symm g).val) hprobes r t hrt hr ht (ζ (n-j.val)) θ hζ
    (fun _ => ∅) (fun _ => by simp only [card_empty]; exact Nat.zero_le _)
    baseline T Pmin hT hTmax hPmin hPlow hbaseline hbaselineBounds B (n-j.val)
    (k (n-j.val)) hk hkmax (fun a : ↥groupsᶜ => V a.val) hVs ρ u vmax hρ0 hρ1 hu hVhi F hF
  have hrow := physical_root_untouched_prime_edge_eq_signed_action groups reindex V probes r t
    hrt Q h ξ ζ k θ baseline ρ hPs hPb hcross qsmall retention code encode ν j hj F
  change row none (row (some (.inr j)) (row none F)) = _ at hrow
  rw [hrow]
  dsimp only [Wroot]
  have hμpoint (g : Fin M) (p : P (reindex.symm g).val) :
      β g p / V (reindex.symm g).val =
        tiltedPhysicalBirthLaw (P := fun g : Fin M => P (reindex.symm g).val)
          (fun g => V (reindex.symm g).val) g (baseline g) p :=
    physical_root_tilted_birth_law (fun g => V (reindex.symm g).val) baseline g p
  simp_rw [hμpoint]
  simpa only [Fintype.card_fin, Fintype.card_coe] using hb
end Bounty.WeakZeroFree
end
section
open Finset Filter
open scoped Topology BigOperators Classical
namespace Bounty.WeakZeroFree
end Bounty.WeakZeroFree
end
end
